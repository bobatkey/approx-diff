{-# OPTIONS --prop --postfix-projections --safe #-}

import Data.Fin as Fin
open Fin using (Fin)
open import categories
  using (Category; HasTerminal; HasProducts; HasCoproducts; HasStrongCoproducts;
         strong-coproducts→coproducts; HasExponentials)
open import signature using (Signature; Model; PointedFPCat; PFPC[_,_,_,_])
import polynomial-functor
import language-syntax

module language-interpretation
  {ℓ} (Sig : Signature ℓ)
  {o m e}
  (𝒞 : Category o m e)
  (𝒞T : HasTerminal 𝒞) (𝒞P : HasProducts 𝒞) (𝒞SC : HasStrongCoproducts 𝒞 𝒞P)
  (𝒞E : HasExponentials 𝒞 𝒞P)
  (let open polynomial-functor.Interp 𝒞T 𝒞P 𝒞SC)
  (let open polynomial-functor using (Poly; extend))
  (Mu : HasMu)
  (let Bool = HasCoproducts.coprod (strong-coproducts→coproducts 𝒞T 𝒞SC)
              (HasTerminal.witness 𝒞T) (HasTerminal.witness 𝒞T))
  (Int : Model PFPC[ 𝒞 , 𝒞T , 𝒞P , Bool ] Sig)
  where

open Category 𝒞
open HasTerminal 𝒞T renaming (witness to 𝟙)
open HasProducts 𝒞P renaming (pair to ⟨_,_⟩)
open HasCoproducts (strong-coproducts→coproducts 𝒞T 𝒞SC) using (coprod; coprod-m; in₁; in₂)
open HasStrongCoproducts 𝒞SC using () renaming (copair to scopair)
open HasExponentials 𝒞E using (lambda; eval) renaming (exp to _⟦→⟧_)
open language-syntax Sig
open HasMu Mu
open Model Int

as-poly : ∀ {Δ} → type Δ → Poly 𝒞 Δ
as-poly (var i)   = Poly.var i
as-poly unit      = Poly.const 𝟙
as-poly (base s)  = Poly.const (⟦sort⟧ s)
as-poly (σ [+] τ) = as-poly σ Poly.+ as-poly τ
as-poly (σ [×] τ) = as-poly σ Poly.× as-poly τ
as-poly (σ [→] τ) = Poly.const (fobj μ-obj (as-poly σ) (λ ()) ⟦→⟧ fobj μ-obj (as-poly τ) (λ ()))
as-poly (μ τ)     = Poly.μ (as-poly τ)

⟦_⟧ty : ∀ {Δ} → type Δ → (Fin Δ → obj) → obj
⟦ τ ⟧ty = fobj μ-obj (as-poly τ)

-- Morphisms in each direction between interpretation of renamed type and interpretation of type in
-- reindexed environment; morphisms suffice for term semantics.
ren-fwd : ∀ {Δ₁ Δ₂} (ρ : TyRen Δ₁ Δ₂) (τ : type Δ₁) {δ : Fin Δ₂ → obj} {δ' : Fin Δ₁ → obj} →
          (∀ i → δ (ρ i) ⇒ δ' i) → ⟦ ρ *ᵗ τ ⟧ty δ ⇒ ⟦ τ ⟧ty δ'
ren-fwd ρ (var i)   fs = fs i
ren-fwd ρ unit      fs = id _
ren-fwd ρ (base s)  fs = id _
ren-fwd ρ (σ [+] τ) fs = coprod-m (ren-fwd ρ σ fs) (ren-fwd ρ τ fs)
ren-fwd ρ (σ [×] τ) fs = prod-m (ren-fwd ρ σ fs) (ren-fwd ρ τ fs)
ren-fwd ρ (σ [→] τ) fs = id _
ren-fwd ρ (μ τ) {δ} {δ'} fs =
  μ-map (as-poly (extᵗ ρ *ᵗ τ)) δ (as-poly τ) δ' (ren-fwd (extᵗ ρ) τ fs')
  where
    M = μ-obj (as-poly τ) δ'

    fs' : ∀ i → extend δ M (extᵗ ρ i) ⇒ extend δ' M i
    fs' Fin.zero    = id _
    fs' (Fin.suc i) = fs i

ren-bwd : ∀ {Δ₁ Δ₂} (ρ : TyRen Δ₁ Δ₂) (τ : type Δ₁) {δ : Fin Δ₂ → obj} {δ' : Fin Δ₁ → obj} →
          (∀ i → δ' i ⇒ δ (ρ i)) → ⟦ τ ⟧ty δ' ⇒ ⟦ ρ *ᵗ τ ⟧ty δ
ren-bwd ρ (var i)   fs = fs i
ren-bwd ρ unit      fs = id _
ren-bwd ρ (base s)  fs = id _
ren-bwd ρ (σ [+] τ) fs = coprod-m (ren-bwd ρ σ fs) (ren-bwd ρ τ fs)
ren-bwd ρ (σ [×] τ) fs = prod-m (ren-bwd ρ σ fs) (ren-bwd ρ τ fs)
ren-bwd ρ (σ [→] τ) fs = id _
ren-bwd ρ (μ τ) {δ} {δ'} fs =
  μ-map (as-poly τ) δ' (as-poly (extᵗ ρ *ᵗ τ)) δ (ren-bwd (extᵗ ρ) τ fs')
  where
    M = μ-obj (as-poly (extᵗ ρ *ᵗ τ)) δ

    fs' : ∀ i → extend δ' M i ⇒ extend δ M (extᵗ ρ i)
    fs' Fin.zero    = id _
    fs' (Fin.suc i) = fs i

-- Morphisms in each direction between interpretation of substituted type and interpretation of type in
-- environment interpreting substituted types.
subst-fwd : ∀ {Δ Δ'} (σ : TySub Δ Δ') (τ : type Δ) {δ : Fin Δ' → obj} {δ' : Fin Δ → obj} →
            (∀ i → ⟦ σ i ⟧ty δ ⇒ δ' i) → ⟦ sub σ τ ⟧ty δ ⇒ ⟦ τ ⟧ty δ'
subst-fwd σ (var i)     fs = fs i
subst-fwd σ unit        fs = id _
subst-fwd σ (base s)    fs = id _
subst-fwd σ (τ₁ [+] τ₂) fs = coprod-m (subst-fwd σ τ₁ fs) (subst-fwd σ τ₂ fs)
subst-fwd σ (τ₁ [×] τ₂) fs = prod-m (subst-fwd σ τ₁ fs) (subst-fwd σ τ₂ fs)
subst-fwd σ (τ₁ [→] τ₂) fs = id _
subst-fwd σ (μ τ) {δ} {δ'} fs =
  μ-map (as-poly (sub (sub-lift σ) τ)) δ (as-poly τ) δ' (subst-fwd (sub-lift σ) τ fs')
  where
    M = μ-obj (as-poly τ) δ'

    fs' : ∀ i → ⟦ sub-lift σ i ⟧ty (extend δ M) ⇒ extend δ' M i
    fs' Fin.zero    = id _
    fs' (Fin.suc i) = fs i ∘ ren-fwd Fin.suc (σ i) {δ' = δ} (λ j → id _)

subst-bwd : ∀ {Δ Δ'} (σ : TySub Δ Δ') (τ : type Δ) {δ : Fin Δ' → obj} {δ' : Fin Δ → obj} →
            (∀ i → δ' i ⇒ ⟦ σ i ⟧ty δ) → ⟦ τ ⟧ty δ' ⇒ ⟦ sub σ τ ⟧ty δ
subst-bwd σ (var i)     fs = fs i
subst-bwd σ unit        fs = id _
subst-bwd σ (base s)    fs = id _
subst-bwd σ (τ₁ [+] τ₂) fs = coprod-m (subst-bwd σ τ₁ fs) (subst-bwd σ τ₂ fs)
subst-bwd σ (τ₁ [×] τ₂) fs = prod-m (subst-bwd σ τ₁ fs) (subst-bwd σ τ₂ fs)
subst-bwd σ (τ₁ [→] τ₂) fs = id _
subst-bwd σ (μ τ) {δ} {δ'} fs =
  μ-map (as-poly τ) δ' (as-poly (sub (sub-lift σ) τ)) δ (subst-bwd (sub-lift σ) τ fs')
  where
    M = μ-obj (as-poly (sub (sub-lift σ) τ)) δ

    fs' : ∀ i → extend δ' M i ⇒ ⟦ sub-lift σ i ⟧ty (extend δ M)
    fs' Fin.zero    = id _
    fs' (Fin.suc i) = ren-bwd Fin.suc (σ i) {δ' = δ} (λ j → id _) ∘ fs i

-- Substitution for bound variable of μ-type, as environment extension.
sub-as-apply-fwd : (τ : type 1) (τ' : type 0) →
                   ⟦ τ [ τ' ] ⟧ty (λ ()) ⇒ ⟦ τ ⟧ty (extend (λ ()) (⟦ τ' ⟧ty (λ ())))
sub-as-apply-fwd τ τ' = subst-fwd (push τ') τ {δ = λ ()} fs
  where
    fs : ∀ i → ⟦ push τ' i ⟧ty (λ ()) ⇒ extend (λ ()) (⟦ τ' ⟧ty (λ ())) i
    fs Fin.zero = id _

sub-as-apply-bwd : (τ : type 1) (τ' : type 0) →
                   ⟦ τ ⟧ty (extend (λ ()) (⟦ τ' ⟧ty (λ ()))) ⇒ ⟦ τ [ τ' ] ⟧ty (λ ())
sub-as-apply-bwd τ τ' = subst-bwd (push τ') τ {δ = λ ()} fs
  where
    fs : ∀ i → extend (λ ()) (⟦ τ' ⟧ty (λ ())) i ⇒ ⟦ push τ' i ⟧ty (λ ())
    fs Fin.zero = id _

⟦_⟧ctxt : ctxt → obj
⟦ emp ⟧ctxt   = 𝟙
⟦ Γ , τ ⟧ctxt = prod ⟦ Γ ⟧ctxt (⟦ τ ⟧ty (λ ()))

⟦_⟧var : ∀ {Γ τ} → Γ ∋ τ → ⟦ Γ ⟧ctxt ⇒ ⟦ τ ⟧ty (λ ())
⟦ zero ⟧var   = p₂
⟦ succ x ⟧var = ⟦ x ⟧var ∘ p₁

open import every using (Every; []; _∷_)
open PointedFPCat PFPC[ 𝒞 , 𝒞T , 𝒞P , Bool ] using (list→product)

mutual
  ⟦_⟧tm : ∀ {Γ τ} → Γ ⊢ τ → ⟦ Γ ⟧ctxt ⇒ ⟦ τ ⟧ty (λ ())
  ⟦ var x ⟧tm           = ⟦ x ⟧var
  ⟦ unit ⟧tm            = to-terminal
  ⟦ inl M ⟧tm           = in₁ ∘ ⟦ M ⟧tm
  ⟦ inr M ⟧tm           = in₂ ∘ ⟦ M ⟧tm
  ⟦ case M M₁ M₂ ⟧tm    = scopair ⟦ M₁ ⟧tm ⟦ M₂ ⟧tm ∘ ⟨ id _ , ⟦ M ⟧tm ⟩
  ⟦ pair M N ⟧tm        = ⟨ ⟦ M ⟧tm , ⟦ N ⟧tm ⟩
  ⟦ fst M ⟧tm           = p₁ ∘ ⟦ M ⟧tm
  ⟦ snd M ⟧tm           = p₂ ∘ ⟦ M ⟧tm
  ⟦ lam M ⟧tm           = lambda ⟦ M ⟧tm
  ⟦ app M N ⟧tm         = eval ∘ ⟨ ⟦ M ⟧tm , ⟦ N ⟧tm ⟩
  ⟦ bop ω Ms ⟧tm        = ⟦op⟧ ω ∘ ⟦ Ms ⟧tms
  ⟦ brel r Ms ⟧tm       = ⟦rel⟧ r ∘ ⟦ Ms ⟧tms
  ⟦ roll {τ = τ} M ⟧tm  = inMap (as-poly τ) (λ ()) ∘ sub-as-apply-fwd τ (μ τ) ∘ ⟦ M ⟧tm
  ⟦ fold {τ = τ} {σ = σ} alg M ⟧tm =
    ⦅ ⟦ alg ⟧tm ∘ prod-m (id _) (sub-as-apply-bwd τ σ) ⦆ ∘ ⟨ id _ , ⟦ M ⟧tm ⟩

  ⟦_⟧tms : ∀ {Γ σs} → Every (λ σ → Γ ⊢ base σ) σs → ⟦ Γ ⟧ctxt ⇒ list→product ⟦sort⟧ σs
  ⟦ [] ⟧tms     = to-terminal
  ⟦ M ∷ Ms ⟧tms = ⟨ ⟦ M ⟧tm , ⟦ Ms ⟧tms ⟩
