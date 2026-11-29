{-# OPTIONS --prop --postfix-projections --safe #-}

module categories where

open import Level using (Level; suc; _⊔_; 0ℓ; Lift; lift)
open import Data.Nat using (ℕ) renaming (zero to nzero; suc to nsuc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import prop using (LiftP; Prf; ⊤; ⟪_⟫; tt; lift)
open import prop-setoid
  using (IsEquivalence; Setoid; module ≈-Reasoning; ⊗-setoid)
  renaming (_⇒_ to _⇒s_)

open IsEquivalence

-- Definition of category, and some basic structure one might want to
-- have.

record Category o m e : Set (suc (o ⊔ m ⊔ e)) where
  no-eta-equality
  field
    obj  : Set o
    _⇒_ : obj → obj → Set m
    _≈_  : ∀ {x y} → x ⇒ y → x ⇒ y → Prop e

    isEquiv : ∀ {x y} → IsEquivalence (_≈_ {x} {y})

    id  : ∀ x → x ⇒ x
    _∘_ : ∀ {x y z} → y ⇒ z → x ⇒ y → x ⇒ z

  infixl 21 _∘_

  field
    ∘-cong : ∀ {x y z} {f₁ f₂ : y ⇒ z} {g₁ g₂ : x ⇒ y} →
      f₁ ≈ f₂ → g₁ ≈ g₂ → (f₁ ∘ g₁) ≈ (f₂ ∘ g₂)

    id-left  : ∀ {x y} {f : x ⇒ y} → (id y ∘ f) ≈ f
    id-right : ∀ {x y} {f : x ⇒ y} → (f ∘ id x) ≈ f
    assoc    : ∀ {w x y z} (f : y ⇒ z) (g : x ⇒ y) (h : w ⇒ x) → ((f ∘ g) ∘ h) ≈ (f ∘ (g ∘ h))

  ≈-refl : ∀ {x y} {f : x ⇒ y} → f ≈ f
  ≈-refl = isEquiv .refl

  ≈-sym : ∀ {x y} {f g : x ⇒ y} → f ≈ g → g ≈ f
  ≈-sym = isEquiv .sym

  ≈-trans : ∀ {x y} {f g h : x ⇒ y} → f ≈ g → g ≈ h → f ≈ h
  ≈-trans = isEquiv .trans

  ∘-cong₁ : ∀ {x y z} {f₁ f₂ : y ⇒ z} {g : x ⇒ y} → f₁ ≈ f₂ → (f₁ ∘ g) ≈ (f₂ ∘ g)
  ∘-cong₁ e = ∘-cong e (isEquiv .refl)

  ∘-cong₂ : ∀ {x y z} {f : y ⇒ z} {g₁ g₂ : x ⇒ y} → g₁ ≈ g₂ → (f ∘ g₁) ≈ (f ∘ g₂)
  ∘-cong₂ e = ∘-cong (isEquiv .refl) e

  head-cong : ∀ {w x y z} {f : y ⇒ z} {g : x ⇒ y} {h : x ⇒ z} {k : w ⇒ x} → (f ∘ g) ≈ h → (f ∘ (g ∘ k)) ≈ (h ∘ k)
  head-cong e = isEquiv .trans (isEquiv .sym (assoc _ _ _)) (∘-cong e (isEquiv .refl))

  head-cong-assoc : ∀ {w x y y' z} {f : y ⇒ z} {g : x ⇒ y} {h₁ : y' ⇒ z} {h₂ : x ⇒ y'} {k : w ⇒ x} →
                    (f ∘ g) ≈ (h₁ ∘ h₂) → (f ∘ (g ∘ k)) ≈ (h₁ ∘ (h₂ ∘ k))
  head-cong-assoc e = isEquiv .trans (head-cong e) (assoc _ _ _)

  head-cancel : ∀ {w x y} {f : x ⇒ y} {g : y ⇒ x} {k : w ⇒ y} → (f ∘ g) ≈ id y → (f ∘ (g ∘ k)) ≈ k
  head-cancel e = isEquiv .trans (head-cong e) id-left

  tail-cong : ∀ {w x y z} {f : y ⇒ z} {g : x ⇒ y} {h : w ⇒ x} {k : w ⇒ y} → (g ∘ h) ≈ k → ((f ∘ g) ∘ h) ≈ (f ∘ k)
  tail-cong e = isEquiv .trans (assoc _ _ _) (∘-cong (isEquiv .refl) e)

  tail-cong-assoc : ∀ {w x x' y z} {f : y ⇒ z} {g : x ⇒ y} {h : w ⇒ x} {k₁ : x' ⇒ y} {k₂ : w ⇒ x'} →
                    (g ∘ h) ≈ (k₁ ∘ k₂) → ((f ∘ g) ∘ h) ≈ ((f ∘ k₁) ∘ k₂)
  tail-cong-assoc e = isEquiv .trans (tail-cong e) (isEquiv .sym (assoc _ _ _))

  tail-cancel : ∀ {w x y} {f : x ⇒ y} {g : w ⇒ x} {h : x ⇒ w} → (g ∘ h) ≈ id x → ((f ∘ g) ∘ h) ≈ f
  tail-cancel e = isEquiv .trans (tail-cong e) id-right

  ≡-to-≈ : ∀ {x y} {f g : x ⇒ y} → f ≡ g → f ≈ g
  ≡-to-≈ ≡.refl = ≈-refl

  ≡-to-⇒ : ∀ {x y} → x ≡ y → x ⇒ y
  ≡-to-⇒ ≡.refl = id _

  ≡-to-⇒-sym-l : ∀ {x y} (e : x ≡ y) → (≡-to-⇒ (≡.sym e) ∘ ≡-to-⇒ e) ≈ id x
  ≡-to-⇒-sym-l ≡.refl = id-left

  id-swap : ∀ {x y}{f : x ⇒ y} → (id y ∘ f) ≈ (f ∘ id x)
  id-swap = isEquiv .trans id-left (≈-sym id-right)

  id-swap-sym : ∀ {x y}{f : x ⇒ y} → (f ∘ id x) ≈ (id y ∘ f)
  id-swap-sym = isEquiv .trans id-right (≈-sym id-left)

  open Setoid renaming (_≈_ to _≃_)

  hom-setoid : obj → obj → Setoid m e
  hom-setoid x y .Carrier = x ⇒ y
  hom-setoid x y ._≃_ = _≈_
  hom-setoid x y .isEquivalence = isEquiv

  hom-setoid-l : ∀ ℓ₁ ℓ₂ → obj → obj → Setoid (ℓ₁ ⊔ m) (ℓ₂ ⊔ e)
  hom-setoid-l ℓ₁ _ x y .Carrier = Lift ℓ₁ (x ⇒ y)
  hom-setoid-l _ ℓ₂ x y ._≃_ (lift f) (lift g) = LiftP ℓ₂ (f ≈ g)
  hom-setoid-l _ _ x y .isEquivalence .refl = lift (isEquiv .refl)
  hom-setoid-l _ _ x y .isEquivalence .sym (lift e) = lift (isEquiv .sym e)
  hom-setoid-l _ _ x y .isEquivalence .trans (lift p) (lift q) = lift (isEquiv .trans p q)

  precompose : ∀ {ℓ₁ ℓ₂} {x y z} (f : y ⇒ x) → hom-setoid-l ℓ₁ ℓ₂ x z ⇒s hom-setoid-l ℓ₁ ℓ₂ y z
  precompose f ._⇒s_.func (lift g) = lift (g ∘ f)
  precompose f ._⇒s_.func-resp-≈ (lift eq) = lift (∘-cong eq ≈-refl)

  record IsIso {x y} (f : x ⇒ y) : Set (m ⊔ e) where
    field
      inverse     : y ⇒ x
      f∘inverse≈id : (f ∘ inverse) ≈ id y
      inverse∘f≈id : (inverse ∘ f) ≈ id x

  IsIso-cong : ∀ {x y} {f g : x ⇒ y} → f ≈ g → IsIso f → IsIso g
  IsIso-cong e i .IsIso.inverse = i .IsIso.inverse
  IsIso-cong e i .IsIso.f∘inverse≈id =
    isEquiv .trans (∘-cong (isEquiv .sym e) (isEquiv .refl)) (i .IsIso.f∘inverse≈id)
  IsIso-cong e i .IsIso.inverse∘f≈id =
    isEquiv .trans (∘-cong (isEquiv .refl) (isEquiv .sym e)) (i .IsIso.inverse∘f≈id)

  record Iso (x y : obj) : Set (m ⊔ e) where
    field
      fwd : x ⇒ y
      bwd : y ⇒ x
      fwd∘bwd≈id : (fwd ∘ bwd) ≈ id y
      bwd∘fwd≈id : (bwd ∘ fwd) ≈ id x

  open IsIso
  open Iso

  IsIso→Iso : ∀ {x y} {f : x ⇒ y} → IsIso f → Iso x y
  IsIso→Iso {f = f} isIso .fwd = f
  IsIso→Iso isIso .bwd = inverse isIso
  IsIso→Iso isIso .fwd∘bwd≈id = f∘inverse≈id isIso
  IsIso→Iso isIso .bwd∘fwd≈id = inverse∘f≈id isIso

  Iso-refl : ∀ {x} → Iso x x
  Iso-refl .Iso.fwd = id _
  Iso-refl .Iso.bwd = id _
  Iso-refl .Iso.fwd∘bwd≈id = id-left
  Iso-refl .Iso.bwd∘fwd≈id = id-left

  Iso-sym : ∀ {x y} → Iso x y → Iso y x
  Iso-sym iso .fwd = iso .bwd
  Iso-sym iso .bwd = iso .fwd
  Iso-sym iso .fwd∘bwd≈id = bwd∘fwd≈id iso
  Iso-sym iso .bwd∘fwd≈id = fwd∘bwd≈id iso

  ∘-inv : ∀ {x y z} {f : y ⇒ z} {f' : z ⇒ y} {g : x ⇒ y} {g' : y ⇒ x} →
          (f ∘ f') ≈ id z → (g ∘ g') ≈ id y → ((f ∘ g) ∘ (g' ∘ f')) ≈ id z
  ∘-inv ff' gg' = ≈-trans (tail-cong (head-cancel gg')) ff'

  Iso-trans : ∀ {x y z} → Iso x y → Iso y z → Iso x z
  Iso-trans iso₁ iso₂ .fwd = (iso₂ .fwd) ∘ (iso₁ .fwd)
  Iso-trans iso₁ iso₂ .bwd = (iso₁ .bwd) ∘ (iso₂ .bwd)
  Iso-trans iso₁ iso₂ .fwd∘bwd≈id = ∘-inv (fwd∘bwd≈id iso₂) (fwd∘bwd≈id iso₁)
  Iso-trans iso₁ iso₂ .bwd∘fwd≈id = ∘-inv (bwd∘fwd≈id iso₁) (bwd∘fwd≈id iso₂)

  opposite : Category o m e
  opposite .obj = obj
  opposite ._⇒_ x y = y ⇒ x
  opposite ._≈_ = _≈_
  opposite .isEquiv = isEquiv
  opposite .id = id
  opposite ._∘_ f g = g ∘ f
  opposite .∘-cong e₁ e₂ = ∘-cong e₂ e₁
  opposite .id-left = id-right
  opposite .id-right = id-left
  opposite .assoc f g h = ≈-sym (assoc h g f)

------------------------------------------------------------------------------
setoid→category : ∀ {o e} → Setoid o e → Category o e e
setoid→category A .Category.obj = A .Setoid.Carrier
setoid→category A .Category._⇒_ x y = Prf (A .Setoid._≈_ x y)
setoid→category A .Category._≈_ _ _ = ⊤
setoid→category A .Category.isEquiv = prop-setoid.⊤-isEquivalence
setoid→category A .Category.id x = ⟪ A .Setoid.refl ⟫
setoid→category A .Category._∘_ ⟪ f ⟫ ⟪ g ⟫ = ⟪ A .Setoid.trans g f ⟫
setoid→category A .Category.∘-cong _ _ = tt
setoid→category A .Category.id-left = tt
setoid→category A .Category.id-right = tt
setoid→category A .Category.assoc _ _ _ = tt

------------------------------------------------------------------------------
-- Terminal objects
record IsTerminal {o m e} (𝒞 : Category o m e) (t : Category.obj 𝒞) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  field
    to-terminal     : ∀ {x} → x ⇒ t
    to-terminal-ext : ∀ {x} (f : x ⇒ t) → to-terminal ≈ f

  to-terminal-unique : ∀ {x} (f g : x ⇒ t) → f ≈ g
  to-terminal-unique f g = ≈-trans (≈-sym (to-terminal-ext f)) (to-terminal-ext g)

record HasTerminal {o m e} (𝒞 : Category o m e) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  field
    witness         : obj
    is-terminal     : IsTerminal 𝒞 witness
  open IsTerminal is-terminal public

------------------------------------------------------------------------------
-- Initial objects
record IsInitial {o m e} (𝒞 : Category o m e) (t : Category.obj 𝒞) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  field
    from-initial     : ∀ {x} → t ⇒ x
    from-initial-ext : ∀ {x} (f : t ⇒ x) → from-initial ≈ f

  from-initial-unique : ∀ {x} (f g : t ⇒ x) → f ≈ g
  from-initial-unique f g = ≈-trans (≈-sym (from-initial-ext f)) (from-initial-ext g)

record HasInitial {o m e} (𝒞 : Category o m e) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  field
    witness         : obj
    is-initial      : IsInitial 𝒞 witness
  open IsInitial is-initial public

op-initial→terminal : ∀ {o m e} {𝒞 : Category o m e} → HasInitial 𝒞 → HasTerminal (Category.opposite 𝒞)
op-initial→terminal i .HasTerminal.witness = i .HasInitial.witness
op-initial→terminal i .HasTerminal.is-terminal .IsTerminal.to-terminal = i .HasInitial.from-initial
op-initial→terminal i .HasTerminal.is-terminal .IsTerminal.to-terminal-ext = i .HasInitial.from-initial-ext

------------------------------------------------------------------------------
-- Coproducts
record HasCoproducts {o m e} (𝒞 : Category o m e) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  field
    coprod : obj → obj → obj
    in₁    : ∀ {x y} → x ⇒ coprod x y
    in₂    : ∀ {x y} → y ⇒ coprod x y
    copair : ∀ {x y z} → x ⇒ z → y ⇒ z → coprod x y ⇒ z

    copair-cong : ∀ {x y z} {f₁ f₂ : x ⇒ z} {g₁ g₂ : y ⇒ z} → f₁ ≈ f₂ → g₁ ≈ g₂ → copair f₁ g₁ ≈ copair f₂ g₂
    copair-in₁ : ∀ {x y z} (f : x ⇒ z) (g : y ⇒ z) → (copair f g ∘ in₁) ≈ f
    copair-in₂ : ∀ {x y z} (f : x ⇒ z) (g : y ⇒ z) → (copair f g ∘ in₂) ≈ g
    copair-ext : ∀ {x y z} (f : coprod x y ⇒ z) → copair (f ∘ in₁) (f ∘ in₂) ≈ f

  copair-natural : ∀ {w x y z} (h : z ⇒ w) (f : x ⇒ z) (g : y ⇒ z) → (h ∘ copair f g) ≈ copair (h ∘ f) (h ∘ g)
  copair-natural h f g =
    begin
      h ∘ copair f g
    ≈˘⟨ copair-ext _ ⟩
      copair ((h ∘ copair f g) ∘ in₁) ((h ∘ copair f g) ∘ in₂)
    ≈⟨ copair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      copair (h ∘ (copair f g ∘ in₁)) (h ∘ (copair f g ∘ in₂))
    ≈⟨ copair-cong (∘-cong ≈-refl (copair-in₁ f g)) (∘-cong ≈-refl (copair-in₂ f g)) ⟩
      copair (h ∘ f) (h ∘ g)
    ∎
    where open ≈-Reasoning isEquiv

  coprod-m : ∀ {x₁ y₁ x₂ y₂} → x₁ ⇒ x₂ → y₁ ⇒ y₂ → coprod x₁ y₁ ⇒ coprod x₂ y₂
  coprod-m f g = copair (in₁ ∘ f) (in₂ ∘ g)

  coprod-m-cong : ∀ {x₁ y₁ x₂ y₂} {f₁ f₂ : x₁ ⇒ x₂} {g₁ g₂ : y₁ ⇒ y₂} →
                  f₁ ≈ f₂ → g₁ ≈ g₂ → coprod-m f₁ g₁ ≈ coprod-m f₂ g₂
  coprod-m-cong f₁≈f₂ g₁≈g₂ = copair-cong (∘-cong ≈-refl f₁≈f₂) (∘-cong ≈-refl g₁≈g₂)

  coprod-m-comp : ∀ {x₁ x₂ y₁ y₂ z₁ z₂} (f₁ : y₁ ⇒ z₁) (f₂ : y₂ ⇒ z₂) (g₁ : x₁ ⇒ y₁) (g₂ : x₂ ⇒ y₂) →
    coprod-m (f₁ ∘ g₁) (f₂ ∘ g₂) ≈ (coprod-m f₁ f₂ ∘ coprod-m g₁ g₂)
  coprod-m-comp f₁ f₂ g₁ g₂ = begin
      copair (in₁ ∘ (f₁ ∘ g₁)) (in₂ ∘ (f₂ ∘ g₂))
    ≈˘⟨ copair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      copair ((in₁ ∘ f₁) ∘ g₁) ((in₂ ∘ f₂) ∘ g₂)
    ≈˘⟨ copair-cong (∘-cong (copair-in₁ _ _) ≈-refl) (∘-cong (copair-in₂ _ _) ≈-refl) ⟩
      copair ((copair (in₁ ∘ f₁) (in₂ ∘ f₂) ∘ in₁) ∘ g₁) ((copair (in₁ ∘ f₁) (in₂ ∘ f₂) ∘ in₂) ∘ g₂)
    ≈⟨ copair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      copair (copair (in₁ ∘ f₁) (in₂ ∘ f₂) ∘ (in₁ ∘ g₁)) (copair (in₁ ∘ f₁) (in₂ ∘ f₂) ∘ (in₂ ∘ g₂))
    ≈˘⟨ copair-natural _ _ _ ⟩
      copair (in₁ ∘ f₁) (in₂ ∘ f₂) ∘ copair (in₁ ∘ g₁) (in₂ ∘ g₂)
    ∎
    where open ≈-Reasoning isEquiv

  coprod-m-id : ∀ {x y} → coprod-m (id x) (id y) ≈ id (coprod x y)
  coprod-m-id {x} {y} = ≈-trans (copair-cong id-swap-sym id-swap-sym) (copair-ext (id _))

  copair-coprod : ∀ {x₁ x₂ y₁ y₂ z} (f₁ : y₁ ⇒ z) (f₂ : y₂ ⇒ z) (g₁ : x₁ ⇒ y₁) (g₂ : x₂ ⇒ y₂) →
    copair (f₁ ∘ g₁) (f₂ ∘ g₂) ≈ (copair f₁ f₂ ∘ coprod-m g₁ g₂)
  copair-coprod f₁ f₂ g₁ g₂ = begin
      copair (f₁ ∘ g₁) (f₂ ∘ g₂)
    ≈˘⟨ copair-cong (∘-cong (copair-in₁ _ _) ≈-refl) (∘-cong (copair-in₂ _ _) ≈-refl) ⟩
      copair ((copair f₁ f₂ ∘ in₁) ∘ g₁) ((copair f₁ f₂ ∘ in₂) ∘ g₂)
    ≈⟨ copair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      copair (copair f₁ f₂ ∘ (in₁ ∘ g₁)) (copair f₁ f₂ ∘ (in₂ ∘ g₂))
    ≈˘⟨ copair-natural _ _ _ ⟩
      copair f₁ f₂ ∘ copair (in₁ ∘ g₁) (in₂ ∘ g₂)
    ∎
    where open ≈-Reasoning isEquiv

  copair-ext0 : ∀ {x y} → copair in₁ in₂ ≈ id (coprod x y)
  copair-ext0 = ≈-trans (≈-sym (copair-cong id-left id-left)) (copair-ext (id _))
  coprod-m-inv : ∀ {x₁ x₂ y₁ y₂} {f : x₁ ⇒ x₂} {f' : x₂ ⇒ x₁} {g : y₁ ⇒ y₂} {g' : y₂ ⇒ y₁} →
                 (f ∘ f') ≈ id _ → (g ∘ g') ≈ id _ → (coprod-m f g ∘ coprod-m f' g') ≈ id _
  coprod-m-inv ff' gg' = ≈-trans (≈-sym (coprod-m-comp _ _ _ _)) (≈-trans (coprod-m-cong ff' gg') coprod-m-id)

  coproduct-preserve-iso : ∀ {x₁ x₂ y₁ y₂} → Iso x₁ x₂ → Iso y₁ y₂ → Iso (coprod x₁ y₁) (coprod x₂ y₂)
  coproduct-preserve-iso x₁≅x₂ y₁≅y₂ .Iso.fwd = coprod-m (x₁≅x₂ .Iso.fwd) (y₁≅y₂ .Iso.fwd)
  coproduct-preserve-iso x₁≅x₂ y₁≅y₂ .Iso.bwd = coprod-m (x₁≅x₂ .Iso.bwd) (y₁≅y₂ .Iso.bwd)
  coproduct-preserve-iso x₁≅x₂ y₁≅y₂ .Iso.fwd∘bwd≈id = coprod-m-inv (x₁≅x₂ .Iso.fwd∘bwd≈id) (y₁≅y₂ .Iso.fwd∘bwd≈id)
  coproduct-preserve-iso x₁≅x₂ y₁≅y₂ .Iso.bwd∘fwd≈id = coprod-m-inv (x₁≅x₂ .Iso.bwd∘fwd≈id) (y₁≅y₂ .Iso.bwd∘fwd≈id)

coproducts-canonical-iso : ∀ {o m e} {𝒞 : Category o m e}
  (CP₁ CP₂ : HasCoproducts 𝒞) →
  ∀ x y → Category.Iso 𝒞 (HasCoproducts.coprod CP₁ x y) (HasCoproducts.coprod CP₂ x y)
coproducts-canonical-iso {𝒞 = 𝒞} CP₁ CP₂ x y = iso
  where
    open Category 𝒞
    open Iso
    module P = HasCoproducts CP₁
    module Q = HasCoproducts CP₂

    iso : Iso (P.coprod x y) (Q.coprod x y)
    iso .fwd = P.copair Q.in₁ Q.in₂
    iso .bwd = Q.copair P.in₁ P.in₂
    iso .fwd∘bwd≈id =
      isEquiv .trans (isEquiv .sym (Q.copair-ext _))
        (isEquiv .trans
          (Q.copair-cong
            (isEquiv .trans (assoc _ _ _) (isEquiv .trans (∘-cong ≈-refl (Q.copair-in₁ _ _)) (isEquiv .trans (P.copair-in₁ _ _) (isEquiv .sym id-left))))
            (isEquiv .trans (assoc _ _ _) (isEquiv .trans (∘-cong ≈-refl (Q.copair-in₂ _ _)) (isEquiv .trans (P.copair-in₂ _ _) (isEquiv .sym id-left)))))
          (Q.copair-ext _))
    iso .bwd∘fwd≈id =
      isEquiv .trans (isEquiv .sym (P.copair-ext _))
        (isEquiv .trans
          (P.copair-cong
            (isEquiv .trans (assoc _ _ _) (isEquiv .trans (∘-cong ≈-refl (P.copair-in₁ _ _)) (isEquiv .trans (Q.copair-in₁ _ _) (isEquiv .sym id-left))))
            (isEquiv .trans (assoc _ _ _) (isEquiv .trans (∘-cong ≈-refl (P.copair-in₂ _ _)) (isEquiv .trans (Q.copair-in₂ _ _) (isEquiv .sym id-left)))))
          (P.copair-ext _))

module _ {o m e} (𝒞 : Category o m e) where

  open Category 𝒞

  record IsProduct (x : obj) (y : obj) (p : obj) (p₁ : p ⇒ x) (p₂ : p ⇒ y) : Set (o ⊔ m ⊔ e) where
    field
      pair : ∀ {z} → z ⇒ x → z ⇒ y → z ⇒ p
      pair-cong : ∀ {z} {f₁ f₂ : z ⇒ x} {g₁ g₂ : z ⇒ y} → f₁ ≈ f₂ → g₁ ≈ g₂ → pair f₁ g₁ ≈ pair f₂ g₂
      pair-p₁ : ∀ {z} (f : z ⇒ x) (g : z ⇒ y) → (p₁ ∘ pair f g) ≈ f
      pair-p₂ : ∀ {z} (f : z ⇒ x) (g : z ⇒ y) → (p₂ ∘ pair f g) ≈ g
      pair-ext : ∀ {z} (f : z ⇒ p) → pair (p₁ ∘ f) (p₂ ∘ f) ≈ f

    pair-natural : ∀ {w z} (h : w ⇒ z) (f : z ⇒ x) (g : z ⇒ y) → (pair f g ∘ h) ≈ pair (f ∘ h) (g ∘ h)
    pair-natural h f g =
      begin
       pair f g ∘ h
      ≈⟨ ≈-sym (pair-ext _) ⟩
        pair (p₁ ∘ (pair f g ∘ h)) (p₂ ∘ (pair f g ∘ h))
      ≈⟨ ≈-sym (pair-cong (assoc _ _ _) (assoc _ _ _)) ⟩
        pair ((p₁ ∘ pair f g) ∘ h) ((p₂ ∘ pair f g) ∘ h)
      ≈⟨ pair-cong (∘-cong (pair-p₁ _ _) ≈-refl) (∘-cong (pair-p₂ _ _) ≈-refl) ⟩
        pair (f ∘ h) (g ∘ h)
      ∎
      where open ≈-Reasoning isEquiv

    pair-ext0 : pair p₁ p₂ ≈ id p
    pair-ext0 = begin pair p₁ p₂
                        ≈⟨ ≈-sym (pair-cong id-right id-right) ⟩
                      pair (p₁ ∘ id _) (p₂ ∘ id _)
                        ≈⟨ pair-ext (id _) ⟩
                      id _ ∎
      where open ≈-Reasoning isEquiv

  IsProduct-cong : ∀ {x y p} {p₁ p₁' : p ⇒ x} {p₂ p₂' : p ⇒ y} →
                   p₁ ≈ p₁' → p₂ ≈ p₂' →
                   IsProduct x y p p₁ p₂ → IsProduct x y p p₁' p₂'
  IsProduct-cong p₁≈p₁' p₂≈p₂' is-product .IsProduct.pair = is-product .IsProduct.pair
  IsProduct-cong p₁≈p₁' p₂≈p₂' is-product .IsProduct.pair-cong = is-product .IsProduct.pair-cong
  IsProduct-cong p₁≈p₁' p₂≈p₂' is-product .IsProduct.pair-p₁ f g = ≈-trans (∘-cong (≈-sym p₁≈p₁') ≈-refl) (is-product .IsProduct.pair-p₁ f g)
  IsProduct-cong p₁≈p₁' p₂≈p₂' is-product .IsProduct.pair-p₂ f g = ≈-trans (∘-cong (≈-sym p₂≈p₂') ≈-refl) (is-product .IsProduct.pair-p₂ f g)
  IsProduct-cong p₁≈p₁' p₂≈p₂' is-product .IsProduct.pair-ext f =
    ≈-trans (is-product .IsProduct.pair-cong (∘-cong (≈-sym p₁≈p₁') ≈-refl) (∘-cong (≈-sym p₂≈p₂') ≈-refl)) (is-product .IsProduct.pair-ext f)

  record Product (x : obj) (y : obj) : Set (o ⊔ m ⊔ e) where
    field
      prod : obj
      p₁   : prod ⇒ x
      p₂   : prod ⇒ y
      isProduct : IsProduct x y prod p₁ p₂
    open IsProduct isProduct public

  product-iso : ∀ {x y} (P₁ P₂ : Product x y) → Iso (Product.prod P₁) (Product.prod P₂)
  product-iso P₁ P₂ .Iso.fwd = Product.pair P₂ (Product.p₁ P₁) (Product.p₂ P₁)
  product-iso P₁ P₂ .Iso.bwd = Product.pair P₁ (Product.p₁ P₂) (Product.p₂ P₂)
  product-iso P₁ P₂ .Iso.fwd∘bwd≈id =
    begin
      Product.pair P₂ (Product.p₁ P₁) (Product.p₂ P₁) ∘ Product.pair P₁ (Product.p₁ P₂) (Product.p₂ P₂)
    ≈⟨ Product.pair-natural P₂ _ _ _ ⟩
      Product.pair P₂ (Product.p₁ P₁ ∘ Product.pair P₁ (Product.p₁ P₂) (Product.p₂ P₂)) (Product.p₂ P₁ ∘ Product.pair P₁ (Product.p₁ P₂) (Product.p₂ P₂))
    ≈⟨ Product.pair-cong P₂ (Product.pair-p₁ P₁ _ _) (Product.pair-p₂ P₁ _ _) ⟩
      Product.pair P₂ (Product.p₁ P₂) (Product.p₂ P₂)
    ≈⟨ Product.pair-ext0 P₂ ⟩
      id _
    ∎
    where open ≈-Reasoning isEquiv
  product-iso P₁ P₂ .Iso.bwd∘fwd≈id =
    begin
      Product.pair P₁ (Product.p₁ P₂) (Product.p₂ P₂) ∘ Product.pair P₂ (Product.p₁ P₁) (Product.p₂ P₁)
    ≈⟨ Product.pair-natural P₁ _ _ _ ⟩
      Product.pair P₁ (Product.p₁ P₂ ∘ Product.pair P₂ (Product.p₁ P₁) (Product.p₂ P₁)) (Product.p₂ P₂ ∘ Product.pair P₂ (Product.p₁ P₁) (Product.p₂ P₁))
    ≈⟨ Product.pair-cong P₁ (Product.pair-p₁ P₂ _ _) (Product.pair-p₂ P₂ _ _) ⟩
      Product.pair P₁ (Product.p₁ P₁) (Product.p₂ P₁)
    ≈⟨ Product.pair-ext0 P₁ ⟩
      id _
    ∎
    where open ≈-Reasoning isEquiv

record HasProducts {o m e} (𝒞 : Category o m e) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  field
    prod : obj → obj → obj
    p₁   : ∀ {x y} → prod x y ⇒ x
    p₂   : ∀ {x y} → prod x y ⇒ y
    pair : ∀ {x y z} → x ⇒ y → x ⇒ z → x ⇒ prod y z

    pair-cong : ∀ {x y z} {f₁ f₂ : x ⇒ y} {g₁ g₂ : x ⇒ z} → f₁ ≈ f₂ → g₁ ≈ g₂ → pair f₁ g₁ ≈ pair f₂ g₂
    pair-p₁ : ∀ {x y z} (f : x ⇒ y) (g : x ⇒ z) → (p₁ ∘ pair f g) ≈ f
    pair-p₂ : ∀ {x y z} (f : x ⇒ y) (g : x ⇒ z) → (p₂ ∘ pair f g) ≈ g
    pair-ext : ∀ {x y z} (f : x ⇒ prod y z) → pair (p₁ ∘ f) (p₂ ∘ f) ≈ f

  pair-cong₁ : ∀ {x y z} {f₁ f₂ : x ⇒ y} {g : x ⇒ z} → f₁ ≈ f₂ → pair f₁ g ≈ pair f₂ g
  pair-cong₁ f≈ = pair-cong f≈ ≈-refl

  pair-cong₂ : ∀ {x y z} {f : x ⇒ y} {g₁ g₂ : x ⇒ z} → g₁ ≈ g₂ → pair f g₁ ≈ pair f g₂
  pair-cong₂ g≈ = pair-cong ≈-refl g≈

  pair-natural : ∀ {w x y z} (h : w ⇒ x) (f : x ⇒ y) (g : x ⇒ z) → (pair f g ∘ h) ≈ pair (f ∘ h) (g ∘ h)
  pair-natural h f g =
    begin
      pair f g ∘ h
    ≈⟨ ≈-sym (pair-ext _) ⟩
      pair (p₁ ∘ (pair f g ∘ h)) (p₂ ∘ (pair f g ∘ h))
    ≈⟨ ≈-sym (pair-cong (assoc _ _ _) (assoc _ _ _)) ⟩
      pair ((p₁ ∘ pair f g) ∘ h) ((p₂ ∘ pair f g) ∘ h)
    ≈⟨ pair-cong (∘-cong (pair-p₁ _ _) ≈-refl) (∘-cong (pair-p₂ _ _) ≈-refl) ⟩
      pair (f ∘ h) (g ∘ h)
    ∎
    where open ≈-Reasoning isEquiv

  prod-m : ∀ {x₁ x₂ y₁ y₂} → x₁ ⇒ y₁ → x₂ ⇒ y₂ → prod x₁ x₂ ⇒ prod y₁ y₂
  prod-m f₁ f₂ = pair (f₁ ∘ p₁) (f₂ ∘ p₂)

  swap : ∀ {x y} → prod x y ⇒ prod y x
  swap = pair p₂ p₁

  swap-involutive : ∀ {x y} → (swap {y} {x} ∘ swap {x} {y}) ≈ id _
  swap-involutive = begin
      pair p₂ p₁ ∘ pair p₂ p₁
    ≈⟨ pair-natural _ _ _ ⟩
      pair (p₂ ∘ pair p₂ p₁) (p₁ ∘ pair p₂ p₁)
    ≈⟨ pair-cong (pair-p₂ _ _) (pair-p₁ _ _) ⟩
      pair p₁ p₂
    ≈˘⟨ pair-cong id-right id-right ⟩
      pair (p₁ ∘ id _) (p₂ ∘ id _)
    ≈⟨ pair-ext (id _) ⟩
      id _
    ∎ where open ≈-Reasoning isEquiv

  swap-natural : ∀ {x₁ x₂ y₁ y₂} (f : x₁ ⇒ y₁) (g : x₂ ⇒ y₂) → (swap ∘ prod-m f g) ≈ (prod-m g f ∘ swap)
  swap-natural f g = begin
      swap ∘ prod-m f g
    ≈⟨ pair-natural _ _ _ ⟩
      pair (p₂ ∘ prod-m f g) (p₁ ∘ prod-m f g)
    ≈⟨ pair-cong (pair-p₂ _ _) (pair-p₁ _ _) ⟩
      pair (g ∘ p₂) (f ∘ p₁)
    ≈˘⟨ pair-cong (∘-cong ≈-refl (pair-p₁ _ _)) (∘-cong ≈-refl (pair-p₂ _ _)) ⟩
      pair (g ∘ (p₁ ∘ swap)) (f ∘ (p₂ ∘ swap))
    ≈˘⟨ pair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      pair ((g ∘ p₁) ∘ swap) ((f ∘ p₂) ∘ swap)
    ≈˘⟨ pair-natural _ _ _ ⟩
      prod-m g f ∘ swap
    ∎ where open ≈-Reasoning isEquiv

  pair-compose : ∀ {x y₁ y₂ z₁ z₂} (f₁ : y₁ ⇒ z₁) (f₂ : y₂ ⇒ z₂) (g₁ : x ⇒ y₁) (g₂ : x ⇒ y₂) →
    (prod-m f₁ f₂ ∘ pair g₁ g₂) ≈ pair (f₁ ∘ g₁) (f₂ ∘ g₂)
  pair-compose f₁ f₂ g₁ g₂ =
    begin
      prod-m f₁ f₂ ∘ pair g₁ g₂
    ≈⟨ pair-natural _ _ _ ⟩
      pair ((f₁ ∘ p₁) ∘ pair g₁ g₂) ((f₂ ∘ p₂) ∘ pair g₁ g₂)
    ≈⟨ pair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      pair (f₁ ∘ (p₁ ∘ pair g₁ g₂)) (f₂ ∘ (p₂ ∘ pair g₁ g₂))
    ≈⟨ pair-cong (∘-cong ≈-refl (pair-p₁ _ _)) (∘-cong ≈-refl (pair-p₂ _ _)) ⟩
      pair (f₁ ∘ g₁) (f₂ ∘ g₂)
    ∎ where open ≈-Reasoning isEquiv

  prod-m-comp : ∀ {x₁ x₂ y₁ y₂ z₁ z₂} (f₁ : y₁ ⇒ z₁) (f₂ : y₂ ⇒ z₂) (g₁ : x₁ ⇒ y₁) (g₂ : x₂ ⇒ y₂) →
    prod-m (f₁ ∘ g₁) (f₂ ∘ g₂) ≈ (prod-m f₁ f₂ ∘ prod-m g₁ g₂)
  prod-m-comp f₁ f₂ g₁ g₂ =
    begin
      pair ((f₁ ∘ g₁) ∘ p₁) ((f₂ ∘ g₂) ∘ p₂)
    ≈⟨ pair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      pair (f₁ ∘ (g₁ ∘ p₁)) (f₂ ∘ (g₂ ∘ p₂))
    ≈˘⟨ pair-compose _ _ _ _ ⟩
      prod-m f₁ f₂ ∘ pair (g₁ ∘ p₁) (g₂ ∘ p₂)
    ∎ where open ≈-Reasoning isEquiv

  prod-m-cong : ∀ {x₁ x₂ y₁ y₂} {f₁ f₂ : x₁ ⇒ y₁} {g₁ g₂ : x₂ ⇒ y₂} →
                f₁ ≈ f₂ → g₁ ≈ g₂ → prod-m f₁ g₁ ≈ prod-m f₂ g₂
  prod-m-cong f₁≈f₂ g₁≈g₂ = pair-cong (∘-cong f₁≈f₂ ≈-refl) (∘-cong g₁≈g₂ ≈-refl)

  pair-ext0 : ∀ {x y} → pair p₁ p₂ ≈ id (prod x y)
  pair-ext0 = ≈-trans (≈-sym (pair-cong id-right id-right)) (pair-ext (id _))
  prodm-pair-interchange : ∀ {w w' x y} (u : w ⇒ w') (v : x ⇒ y) →
                           (prod-m u (id _) ∘ pair p₁ (v ∘ p₂)) ≈ (pair p₁ (v ∘ p₂) ∘ prod-m u (id _))
  prodm-pair-interchange u v = begin
      prod-m u (id _) ∘ pair p₁ (v ∘ p₂)
    ≈⟨ pair-compose _ _ _ _ ⟩
      pair (u ∘ p₁) (id _ ∘ (v ∘ p₂))
    ≈⟨ pair-cong ≈-refl id-left ⟩
      pair (u ∘ p₁) (v ∘ p₂)
    ≈˘⟨ pair-cong (pair-p₁ _ _) (tail-cong (≈-trans (pair-p₂ _ _) id-left)) ⟩
      pair (p₁ ∘ prod-m u (id _)) ((v ∘ p₂) ∘ prod-m u (id _))
    ≈˘⟨ pair-natural _ _ _ ⟩
      pair p₁ (v ∘ p₂) ∘ prod-m u (id _)
    ∎ where open ≈-Reasoning isEquiv

  prod-m-id : ∀ {x y} → prod-m (id x) (id y) ≈ id (prod x y)
  prod-m-id = ≈-trans (pair-cong id-left id-left) pair-ext0

  strong-pair : ∀ {w x y z} (q : y ⇒ z) (h : w ⇒ x) (g : w ⇒ y) → (pair p₁ (q ∘ p₂) ∘ pair h g) ≈ pair h (q ∘ g)
  strong-pair q h g = ≈-trans (pair-natural _ _ _) (pair-cong (pair-p₁ _ _) (tail-cong (pair-p₂ _ _)))

  strong-square : ∀ {w w' x x' y y'} {u : w ⇒ w'} {m : x ⇒ x'} {q' : x ⇒ y} {q : x' ⇒ y'} {v : y ⇒ y'} →
                  (q ∘ m) ≈ (v ∘ q') → (pair p₁ (q ∘ p₂) ∘ prod-m u m) ≈ (prod-m u v ∘ pair p₁ (q' ∘ p₂))
  strong-square sq =
    ≈-trans (strong-pair _ _ _)
            (≈-trans (pair-cong₂ (head-cong-assoc sq))
                     (≈-sym (pair-compose _ _ _ _)))

  -- Strong (w-threading) projections and product action: the counterparts of
  -- p₁/p₂/prod-m in the co-Kleisli category for the (prod w ⋅) comonad.
  strong-p₁ : ∀ {w x₁ x₂} → prod w (prod x₁ x₂) ⇒ prod w x₁
  strong-p₁ = pair p₁ (p₁ ∘ p₂)

  strong-p₂ : ∀ {w x₁ x₂} → prod w (prod x₁ x₂) ⇒ prod w x₂
  strong-p₂ = pair p₁ (p₂ ∘ p₂)

  strong-prod-m : ∀ {w x₁ x₂ y₁ y₂} → prod w x₁ ⇒ y₁ → prod w x₂ ⇒ y₂ → prod w (prod x₁ x₂) ⇒ prod y₁ y₂
  strong-prod-m f g = pair (f ∘ strong-p₁) (g ∘ strong-p₂)

  strong-prod-m-cong : ∀ {w x₁ x₂ y₁ y₂} {f₁ f₂ : prod w x₁ ⇒ y₁} {g₁ g₂ : prod w x₂ ⇒ y₂} →
                       f₁ ≈ f₂ → g₁ ≈ g₂ → strong-prod-m f₁ g₁ ≈ strong-prod-m f₂ g₂
  strong-prod-m-cong f≈ g≈ = pair-cong (∘-cong f≈ ≈-refl) (∘-cong g≈ ≈-refl)

  strong-p₁-natural : ∀ {w w' x₁ x₂ y₁ y₂} (u : w ⇒ w') (v₁ : x₁ ⇒ y₁) (v₂ : x₂ ⇒ y₂) →
                      (strong-p₁ ∘ prod-m u (prod-m v₁ v₂)) ≈ (prod-m u v₁ ∘ strong-p₁)
  strong-p₁-natural u v₁ v₂ =
    begin
      strong-p₁ ∘ prod-m u (prod-m v₁ v₂)
    ≈⟨ pair-natural _ _ _ ⟩
      pair (p₁ ∘ prod-m u (prod-m v₁ v₂)) ((p₁ ∘ p₂) ∘ prod-m u (prod-m v₁ v₂))
    ≈⟨ pair-cong (pair-p₁ _ _) (assoc _ _ _) ⟩
      pair (u ∘ p₁) (p₁ ∘ (p₂ ∘ prod-m u (prod-m v₁ v₂)))
    ≈⟨ pair-cong₂ (∘-cong ≈-refl (pair-p₂ _ _)) ⟩
      pair (u ∘ p₁) (p₁ ∘ (prod-m v₁ v₂ ∘ p₂))
    ≈˘⟨ pair-cong₂ (assoc _ _ _) ⟩
      pair (u ∘ p₁) ((p₁ ∘ prod-m v₁ v₂) ∘ p₂)
    ≈⟨ pair-cong₂ (∘-cong (pair-p₁ _ _) ≈-refl) ⟩
      pair (u ∘ p₁) ((v₁ ∘ p₁) ∘ p₂)
    ≈⟨ pair-cong₂ (assoc _ _ _) ⟩
      pair (u ∘ p₁) (v₁ ∘ (p₁ ∘ p₂))
    ≈˘⟨ pair-compose _ _ _ _ ⟩
      prod-m u v₁ ∘ strong-p₁
    ∎ where open ≈-Reasoning isEquiv

  strong-p₂-natural : ∀ {w w' x₁ x₂ y₁ y₂} (u : w ⇒ w') (v₁ : x₁ ⇒ y₁) (v₂ : x₂ ⇒ y₂) →
                      (strong-p₂ ∘ prod-m u (prod-m v₁ v₂)) ≈ (prod-m u v₂ ∘ strong-p₂)
  strong-p₂-natural u v₁ v₂ =
    begin
      strong-p₂ ∘ prod-m u (prod-m v₁ v₂)
    ≈⟨ pair-natural _ _ _ ⟩
      pair (p₁ ∘ prod-m u (prod-m v₁ v₂)) ((p₂ ∘ p₂) ∘ prod-m u (prod-m v₁ v₂))
    ≈⟨ pair-cong (pair-p₁ _ _) (assoc _ _ _) ⟩
      pair (u ∘ p₁) (p₂ ∘ (p₂ ∘ prod-m u (prod-m v₁ v₂)))
    ≈⟨ pair-cong₂ (∘-cong ≈-refl (pair-p₂ _ _)) ⟩
      pair (u ∘ p₁) (p₂ ∘ (prod-m v₁ v₂ ∘ p₂))
    ≈˘⟨ pair-cong₂ (assoc _ _ _) ⟩
      pair (u ∘ p₁) ((p₂ ∘ prod-m v₁ v₂) ∘ p₂)
    ≈⟨ pair-cong₂ (∘-cong (pair-p₂ _ _) ≈-refl) ⟩
      pair (u ∘ p₁) ((v₂ ∘ p₂) ∘ p₂)
    ≈⟨ pair-cong₂ (assoc _ _ _) ⟩
      pair (u ∘ p₁) (v₂ ∘ (p₂ ∘ p₂))
    ≈˘⟨ pair-compose _ _ _ _ ⟩
      prod-m u v₂ ∘ strong-p₂
    ∎ where open ≈-Reasoning isEquiv

  strong-prod-m-pair : ∀ {w x₁ x₂ y₁ y₂ z} (f : prod w x₁ ⇒ y₁) (g : prod w x₂ ⇒ y₂)
                       (h : z ⇒ w) (c₁ : z ⇒ x₁) (c₂ : z ⇒ x₂) →
                       (strong-prod-m f g ∘ pair h (pair c₁ c₂)) ≈ pair (f ∘ pair h c₁) (g ∘ pair h c₂)
  strong-prod-m-pair f g h c₁ c₂ =
    ≈-trans (pair-natural _ _ _)
      (pair-cong (tail-cong (≈-trans (strong-pair _ _ _) (pair-cong₂ (pair-p₁ _ _))))
                 (tail-cong (≈-trans (strong-pair _ _ _) (pair-cong₂ (pair-p₂ _ _)))))

  strong-prod-m-post : ∀ {w x₁ x₂ y₁ y₂ z₁ z₂} (s₁ : y₁ ⇒ z₁) (s₂ : y₂ ⇒ z₂)
                       (f : prod w x₁ ⇒ y₁) (g : prod w x₂ ⇒ y₂) →
                       (prod-m s₁ s₂ ∘ strong-prod-m f g) ≈ strong-prod-m (s₁ ∘ f) (s₂ ∘ g)
  strong-prod-m-post s₁ s₂ f g = ≈-trans (pair-compose _ _ _ _) (≈-sym (pair-cong (assoc _ _ _) (assoc _ _ _)))

  strong-prod-m-pre : ∀ {w w' x₁ x₂ y₁ y₂ z₁ z₂} (f : prod w' x₁ ⇒ y₁) (g : prod w' x₂ ⇒ y₂)
                      (u : w ⇒ w') (v₁ : z₁ ⇒ x₁) (v₂ : z₂ ⇒ x₂) →
                      (strong-prod-m f g ∘ prod-m u (prod-m v₁ v₂)) ≈ strong-prod-m (f ∘ prod-m u v₁) (g ∘ prod-m u v₂)
  strong-prod-m-pre f g u v₁ v₂ =
    ≈-trans (pair-natural _ _ _)
      (pair-cong
        (tail-cong-assoc (strong-square (pair-p₁ _ _)))
        (tail-cong-assoc (strong-square (pair-p₂ _ _))))

  strong-prod-m-natural : ∀ {w w' x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂'}
                          {f : prod w x₁ ⇒ y₁} {g : prod w x₂ ⇒ y₂}
                          {f' : prod w' x₁' ⇒ y₁'} {g' : prod w' x₂' ⇒ y₂'}
                          {u : w ⇒ w'} {v₁ : x₁ ⇒ x₁'} {v₂ : x₂ ⇒ x₂'} {s₁ : y₁ ⇒ y₁'} {s₂ : y₂ ⇒ y₂'} →
                          (f' ∘ prod-m u v₁) ≈ (s₁ ∘ f) → (g' ∘ prod-m u v₂) ≈ (s₂ ∘ g) →
                          (strong-prod-m f' g' ∘ prod-m u (prod-m v₁ v₂)) ≈ (prod-m s₁ s₂ ∘ strong-prod-m f g)
  strong-prod-m-natural sq₁ sq₂ =
    ≈-trans (strong-prod-m-pre _ _ _ _ _)
      (≈-trans (strong-prod-m-cong sq₁ sq₂) (≈-sym (strong-prod-m-post _ _ _ _)))

  strong-prod-m-comp : ∀ {w x₁ x₂ y₁ y₂ z₁ z₂} (f : prod w y₁ ⇒ z₁) (g : prod w y₂ ⇒ z₂)
                          (h : prod w x₁ ⇒ y₁) (k : prod w x₂ ⇒ y₂) →
                          (strong-prod-m f g ∘ pair p₁ (strong-prod-m h k))
                            ≈ strong-prod-m (f ∘ pair p₁ h) (g ∘ pair p₁ k)
  strong-prod-m-comp f g h k =
    ≈-trans (strong-prod-m-pair f g p₁ _ _)
      (≈-sym (pair-cong
        (tail-cong (≈-trans (pair-natural _ _ _) (pair-cong₁ (pair-p₁ _ _))))
        (tail-cong (≈-trans (pair-natural _ _ _) (pair-cong₁ (pair-p₁ _ _))))))

  prod-m-inv : ∀ {x₁ x₂ y₁ y₂} {f : x₁ ⇒ x₂} {f' : x₂ ⇒ x₁} {g : y₁ ⇒ y₂} {g' : y₂ ⇒ y₁} →
               (f ∘ f') ≈ id _ → (g ∘ g') ≈ id _ → (prod-m f g ∘ prod-m f' g') ≈ id _
  prod-m-inv ff' gg' =
    ≈-trans (pair-compose _ _ _ _)
            (≈-trans (pair-cong (≈-sym (assoc _ _ _)) (≈-sym (assoc _ _ _))) (≈-trans (prod-m-cong ff' gg') prod-m-id))

  product-preserves-iso : ∀ {x₁ x₂ y₁ y₂} → Iso x₁ x₂ → Iso y₁ y₂ → Iso (prod x₁ y₁) (prod x₂ y₂)
  product-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.fwd = prod-m (x₁≅x₂ .Iso.fwd) (y₁≅y₂ .Iso.fwd)
  product-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.bwd = prod-m (x₁≅x₂ .Iso.bwd) (y₁≅y₂ .Iso.bwd)
  product-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.fwd∘bwd≈id = prod-m-inv (x₁≅x₂ .Iso.fwd∘bwd≈id) (y₁≅y₂ .Iso.fwd∘bwd≈id)
  product-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.bwd∘fwd≈id = prod-m-inv (x₁≅x₂ .Iso.bwd∘fwd≈id) (y₁≅y₂ .Iso.bwd∘fwd≈id)

  getProduct : ∀ (x y : obj) → Product 𝒞 x y
  getProduct x y .Product.prod = prod x y
  getProduct x y .Product.p₁ = p₁
  getProduct x y .Product.p₂ = p₂
  getProduct x y .Product.isProduct .IsProduct.pair = pair
  getProduct x y .Product.isProduct .IsProduct.pair-cong = pair-cong
  getProduct x y .Product.isProduct .IsProduct.pair-p₁ = pair-p₁
  getProduct x y .Product.isProduct .IsProduct.pair-p₂ = pair-p₂
  getProduct x y .Product.isProduct .IsProduct.pair-ext = pair-ext

make-HasProducts : ∀ {o m e} (𝒞 : Category o m e) → (∀ x y → Product 𝒞 x y) → HasProducts 𝒞
make-HasProducts 𝒞 p .HasProducts.prod x y = p x y .Product.prod
make-HasProducts 𝒞 p .HasProducts.p₁ = p _ _ .Product.p₁
make-HasProducts 𝒞 p .HasProducts.p₂ = p _ _ .Product.p₂
make-HasProducts 𝒞 p .HasProducts.pair = p _ _ .Product.pair
make-HasProducts 𝒞 p .HasProducts.pair-cong = p _ _ .Product.pair-cong
make-HasProducts 𝒞 p .HasProducts.pair-p₁ = p _ _ .Product.pair-p₁
make-HasProducts 𝒞 p .HasProducts.pair-p₂ = p _ _ .Product.pair-p₂
make-HasProducts 𝒞 p .HasProducts.pair-ext = p _ _ .Product.pair-ext

op-coproducts→products : ∀ {o m e} {𝒞 : Category o m e} → HasCoproducts 𝒞 → HasProducts (Category.opposite 𝒞)
op-coproducts→products cp .HasProducts.prod = cp .HasCoproducts.coprod
op-coproducts→products cp .HasProducts.p₁ = cp .HasCoproducts.in₁
op-coproducts→products cp .HasProducts.p₂ = cp .HasCoproducts.in₂
op-coproducts→products cp .HasProducts.pair = cp .HasCoproducts.copair
op-coproducts→products cp .HasProducts.pair-cong = HasCoproducts.copair-cong cp
op-coproducts→products cp .HasProducts.pair-p₁ = HasCoproducts.copair-in₁ cp
op-coproducts→products cp .HasProducts.pair-p₂ = HasCoproducts.copair-in₂ cp
op-coproducts→products cp .HasProducts.pair-ext = HasCoproducts.copair-ext cp

-- coKleisli category for the (prod w ⋅) comonad: morphisms X → Y are prod w X ⇒ Y in 𝒞.
-- Identity is p₂; composition is f ∘ pair p₁ g.
module _ {o m e} {𝒞 : Category o m e} (P : HasProducts 𝒞) (w : Category.obj 𝒞) where
  open Category 𝒞
  open HasProducts P

  coKleisli-prod : Category o m e
  coKleisli-prod .Category.obj              = obj
  coKleisli-prod .Category._⇒_ X Y          = prod w X ⇒ Y
  coKleisli-prod .Category._≈_              = _≈_
  coKleisli-prod .Category.isEquiv          = isEquiv
  coKleisli-prod .Category.id _             = p₂
  coKleisli-prod .Category._∘_ f g          = f ∘ pair p₁ g
  coKleisli-prod .Category.∘-cong f≈ g≈     = ∘-cong f≈ (pair-cong ≈-refl g≈)
  coKleisli-prod .Category.id-left          = pair-p₂ _ _
  coKleisli-prod .Category.id-right {f = f} = begin
      f ∘ pair p₁ p₂
    ≈⟨ ∘-cong ≈-refl pair-ext0 ⟩
      f ∘ id _
    ≈⟨ id-right ⟩
      f
    ∎ where open ≈-Reasoning isEquiv
  coKleisli-prod .Category.assoc f g h      = begin
      (f ∘ pair p₁ g) ∘ pair p₁ h
    ≈⟨ assoc _ _ _ ⟩
      f ∘ (pair p₁ g ∘ pair p₁ h)
    ≈⟨ ∘-cong ≈-refl (pair-natural _ _ _) ⟩
      f ∘ pair (p₁ ∘ pair p₁ h) (g ∘ pair p₁ h)
    ≈⟨ ∘-cong ≈-refl (pair-cong (pair-p₁ _ _) ≈-refl) ⟩
      f ∘ pair p₁ (g ∘ pair p₁ h)
    ∎ where open ≈-Reasoning isEquiv

record HasStrongCoproducts {o m e} (𝒞 : Category o m e) (P : HasProducts 𝒞) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  open HasProducts P
  field
    coprod : obj → obj → obj
    in₁    : ∀ {x y} → x ⇒ coprod x y
    in₂    : ∀ {x y} → y ⇒ coprod x y
    copair : ∀ {w x y z} → prod w x ⇒ z → prod w y ⇒ z → prod w (coprod x y) ⇒ z

    copair-cong : ∀ {w x y z} {f₁ f₂ : prod w x ⇒ z} {g₁ g₂ : prod w y ⇒ z} →
                  f₁ ≈ f₂ → g₁ ≈ g₂ → copair f₁ g₁ ≈ copair f₂ g₂
    copair-in₁  : ∀ {w x y z} (f : prod w x ⇒ z) (g : prod w y ⇒ z) → (copair f g ∘ pair p₁ (in₁ ∘ p₂)) ≈ f
    copair-in₂  : ∀ {w x y z} (f : prod w x ⇒ z) (g : prod w y ⇒ z) → (copair f g ∘ pair p₁ (in₂ ∘ p₂)) ≈ g
    copair-ext  : ∀ {w x y z} (h : prod w (coprod x y) ⇒ z) →
                  copair (h ∘ pair p₁ (in₁ ∘ p₂)) (h ∘ pair p₁ (in₂ ∘ p₂)) ≈ h

  copair-cong₁ : ∀ {w x y z} {f₁ f₂ : prod w x ⇒ z} {g : prod w y ⇒ z} → f₁ ≈ f₂ → copair f₁ g ≈ copair f₂ g
  copair-cong₁ f≈ = copair-cong f≈ ≈-refl

  copair-cong₂ : ∀ {w x y z} {f : prod w x ⇒ z} {g₁ g₂ : prod w y ⇒ z} → g₁ ≈ g₂ → copair f g₁ ≈ copair f g₂
  copair-cong₂ g≈ = copair-cong ≈-refl g≈

  copair-ext0 : ∀ {w x y} → copair (in₁ ∘ p₂ {w} {x}) (in₂ ∘ p₂ {w} {y}) ≈ p₂
  copair-ext0 = ≈-trans (copair-cong (≈-sym (pair-p₂ _ _)) (≈-sym (pair-p₂ _ _))) (copair-ext p₂)

  copair-reindex : ∀ {w w' x y z} (u : w ⇒ w') (f : prod w' x ⇒ z) (g : prod w' y ⇒ z) →
                   (copair f g ∘ prod-m u (id _)) ≈ copair (f ∘ prod-m u (id _)) (g ∘ prod-m u (id _))
  copair-reindex {w' = w'} {x} {y} {z} u f g =
    ≈-trans (≈-sym (copair-ext _)) (copair-cong (c in₁ (copair-in₁ f g)) (c in₂ (copair-in₂ f g)))
    where
      c : ∀ {v} (ι : v ⇒ coprod x y) {h : prod w' v ⇒ z} → (copair f g ∘ pair p₁ (ι ∘ p₂)) ≈ h →
          ((copair f g ∘ prod-m u (id _)) ∘ pair p₁ (ι ∘ p₂)) ≈ (h ∘ prod-m u (id _))
      c ι e = ≈-trans (tail-cong (prodm-pair-interchange u ι)) (head-cong e)

  copair-natural : ∀ {w x y z z'} (h : z ⇒ z') (f : prod w x ⇒ z) (g : prod w y ⇒ z) →
                   (h ∘ copair f g) ≈ copair (h ∘ f) (h ∘ g)
  copair-natural h f g = begin
      h ∘ copair f g
    ≈˘⟨ copair-ext _ ⟩
      copair ((h ∘ copair f g) ∘ pair p₁ (in₁ ∘ p₂)) ((h ∘ copair f g) ∘ pair p₁ (in₂ ∘ p₂))
    ≈⟨ copair-cong (assoc _ _ _) (assoc _ _ _) ⟩
      copair (h ∘ (copair f g ∘ pair p₁ (in₁ ∘ p₂))) (h ∘ (copair f g ∘ pair p₁ (in₂ ∘ p₂)))
    ≈⟨ copair-cong (∘-cong ≈-refl (copair-in₁ f g)) (∘-cong ≈-refl (copair-in₂ f g)) ⟩
      copair (h ∘ f) (h ∘ g)
    ∎ where open ≈-Reasoning isEquiv

-- The section sect = pair to-terminal (id _) : X ⇒ witness × X of p₂ (witness terminal),
-- i.e. the unitor X ≅ witness × X, and how it interacts with composition.
module Unitor {o m e} {𝒞 : Category o m e} (T : HasTerminal 𝒞) (P : HasProducts 𝒞) where
  open Category 𝒞
  open HasTerminal T
  open HasProducts P

  sect : ∀ {X} → X ⇒ prod witness X
  sect = pair to-terminal (id _)

  sect-pre : ∀ {X Y} (f : X ⇒ Y) → (sect ∘ f) ≈ pair to-terminal f
  sect-pre f = ≈-trans (pair-natural _ _ _) (pair-cong (≈-sym (to-terminal-ext _)) id-left)

  sect-post : ∀ {X Y} (g : X ⇒ Y) → (pair p₁ (g ∘ p₂) ∘ sect) ≈ pair to-terminal g
  sect-post g = ≈-trans (strong-pair _ _ _) (pair-cong₂ id-right)

  sect-natural : ∀ {X Y} (f : X ⇒ Y) → (sect ∘ f) ≈ (pair p₁ (f ∘ p₂) ∘ sect)
  sect-natural f = ≈-trans (sect-pre f) (≈-sym (sect-post f))

  unitor-natural : ∀ {X Y} (h : prod witness X ⇒ Y) → (sect ∘ h) ≈ pair p₁ h
  unitor-natural h = ≈-trans (sect-pre h) (pair-cong (to-terminal-unique _ _) ≈-refl)

  unitor-comp : ∀ {X Y Z} (f : prod witness Y ⇒ Z) (g : prod witness X ⇒ Y) →
                ((f ∘ sect) ∘ (g ∘ sect)) ≈ ((f ∘ pair p₁ g) ∘ sect)
  unitor-comp f g = begin
      (f ∘ sect) ∘ (g ∘ sect)
    ≈⟨ assoc _ _ _ ⟩
      f ∘ (sect ∘ (g ∘ sect))
    ≈⟨ ∘-cong₂ (≈-sym (assoc _ _ _)) ⟩
      f ∘ ((sect ∘ g) ∘ sect)
    ≈⟨ ∘-cong₂ (∘-cong₁ (unitor-natural g)) ⟩
      f ∘ (pair p₁ g ∘ sect)
    ≈⟨ ≈-sym (assoc _ _ _) ⟩
      (f ∘ pair p₁ g) ∘ sect
    ∎ where open ≈-Reasoning isEquiv

strong-coproducts→coproducts : ∀ {o m e} {𝒞 : Category o m e} {P : HasProducts 𝒞}
                               → HasTerminal 𝒞 → HasStrongCoproducts 𝒞 P → HasCoproducts 𝒞
strong-coproducts→coproducts {𝒞 = 𝒞} {P = P} T SCP = result
  where
    open Category 𝒞
    open HasProducts P
    open HasTerminal T renaming (witness to 𝟙)
    open HasStrongCoproducts SCP
      using (in₁; in₂)
      renaming (coprod to scoprod; copair to scopair;
                copair-cong to scopair-cong; copair-in₁ to scopair-in₁;
                copair-in₂ to scopair-in₂; copair-ext to scopair-ext)

    open Unitor T P

    cin : ∀ {x y z} (f : x ⇒ z) (g : y ⇒ z) {v} (ι : v ⇒ scoprod x y) {h : v ⇒ z} →
          (scopair (f ∘ p₂) (g ∘ p₂) ∘ pair p₁ (ι ∘ p₂)) ≈ (h ∘ p₂) → ((scopair (f ∘ p₂) (g ∘ p₂) ∘ sect) ∘ ι) ≈ h
    cin f g ι e = ≈-trans (tail-cong (sect-natural ι)) (≈-trans (head-cong e) (tail-cancel (pair-p₂ _ _)))

    result : HasCoproducts 𝒞
    result .HasCoproducts.coprod = scoprod
    result .HasCoproducts.in₁ = in₁
    result .HasCoproducts.in₂ = in₂
    result .HasCoproducts.copair f g = scopair (f ∘ p₂) (g ∘ p₂) ∘ sect
    result .HasCoproducts.copair-cong f₁≈f₂ g₁≈g₂ =
      ∘-cong (scopair-cong (∘-cong f₁≈f₂ ≈-refl) (∘-cong g₁≈g₂ ≈-refl)) ≈-refl
    result .HasCoproducts.copair-in₁ f g = cin f g in₁ (scopair-in₁ _ _)
    result .HasCoproducts.copair-in₂ f g = cin f g in₂ (scopair-in₂ _ _)
    result .HasCoproducts.copair-ext {x} {y} {z} h = begin
        scopair ((h ∘ in₁) ∘ p₂) ((h ∘ in₂) ∘ p₂) ∘ sect
      ≈⟨ ∘-cong (scopair-cong (assoc _ _ _) (assoc _ _ _)) ≈-refl ⟩
        scopair (h ∘ (in₁ ∘ p₂)) (h ∘ (in₂ ∘ p₂)) ∘ sect
      ≈˘⟨ ∘-cong (scopair-cong (∘-cong ≈-refl (pair-p₂ _ _)) (∘-cong ≈-refl (pair-p₂ _ _))) ≈-refl ⟩
        scopair (h ∘ (p₂ ∘ pair p₁ (in₁ ∘ p₂))) (h ∘ (p₂ ∘ pair p₁ (in₂ ∘ p₂))) ∘ sect
      ≈˘⟨ ∘-cong (scopair-cong (assoc _ _ _) (assoc _ _ _)) ≈-refl ⟩
        scopair ((h ∘ p₂) ∘ pair p₁ (in₁ ∘ p₂)) ((h ∘ p₂) ∘ pair p₁ (in₂ ∘ p₂)) ∘ sect
      ≈⟨ ∘-cong (scopair-ext (h ∘ p₂)) ≈-refl ⟩
        (h ∘ p₂) ∘ sect
      ≈⟨ assoc _ _ _ ⟩
        h ∘ (p₂ ∘ sect)
      ≈⟨ ∘-cong ≈-refl (pair-p₂ _ _) ⟩
        h ∘ id _
      ≈⟨ id-right ⟩
        h
      ∎ where open ≈-Reasoning isEquiv

record HasExponentials {o m e} (𝒞 : Category o m e) (P : HasProducts 𝒞) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  open HasProducts P
  field
    exp    : obj → obj → obj
    eval   : ∀ {x y} → prod (exp x y) x ⇒ y
    lambda : ∀ {x y z} → prod x y ⇒ z → x ⇒ exp y z

    lambda-cong : ∀ {x y z} {f₁ f₂ : prod x y ⇒ z} → f₁ ≈ f₂ → lambda f₁ ≈ lambda f₂
    eval-lambda : ∀ {x y z} (f : prod x y ⇒ z) → (eval ∘ prod-m (lambda f) (id _)) ≈ f
    lambda-ext  : ∀ {x y z} (f : x ⇒ exp y z) → lambda (eval ∘ prod-m f (id _)) ≈ f

  lambda-natural : ∀ {x₁ x₂ y z} (f : x₁ ⇒ x₂) (g : prod x₂ y ⇒ z) →
                   (lambda g ∘ f) ≈ lambda (g ∘ prod-m f (id _))
  lambda-natural f g = begin
      lambda g ∘ f
    ≈˘⟨ lambda-ext _ ⟩
      lambda (eval ∘ prod-m (lambda g ∘ f) (id _))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (prod-m-cong ≈-refl id-left)) ⟩
      lambda (eval ∘ prod-m (lambda g ∘ f) (id _ ∘ id _))
    ≈⟨ lambda-cong (∘-cong ≈-refl (prod-m-comp (lambda g) (id _) f (id _))) ⟩
      lambda (eval ∘ (prod-m (lambda g) (id _) ∘ prod-m f (id _)))
    ≈˘⟨ lambda-cong (assoc _ _ _) ⟩
      lambda ((eval ∘ prod-m (lambda g) (id _)) ∘ prod-m f (id _))
    ≈⟨ lambda-cong (∘-cong (eval-lambda g) ≈-refl) ⟩
      lambda (g ∘ prod-m f (id _))
    ∎
    where open ≈-Reasoning isEquiv

  exp-fmor : ∀ {x₁ x₂ y₁ y₂} → x₂ ⇒ x₁ → y₁ ⇒ y₂ → exp x₁ y₁ ⇒ exp x₂ y₂
  exp-fmor f g = lambda (g ∘ (eval ∘ (prod-m (id _) f)))

  exp-cong : ∀ {x₁ x₂ y₁ y₂} {f₁ f₂ : x₂ ⇒ x₁} {g₁ g₂ : y₁ ⇒ y₂} →
             f₁ ≈ f₂ → g₁ ≈ g₂ → exp-fmor f₁ g₁ ≈ exp-fmor f₂ g₂
  exp-cong f₁≈f₂ g₁≈g₂ = lambda-cong (∘-cong g₁≈g₂ (∘-cong ≈-refl (prod-m-cong ≈-refl f₁≈f₂)))

  exp-id : ∀ {x y} → exp-fmor (id x) (id y) ≈ id (exp x y)
  exp-id = begin
      lambda (id _ ∘ (eval ∘ prod-m (id _) (id _)))
    ≈⟨ lambda-cong id-left ⟩
      lambda (eval ∘ prod-m (id _) (id _))
    ≈⟨ lambda-ext (id _) ⟩
      id _
    ∎
    where open ≈-Reasoning isEquiv

  exp-comp : ∀ {x₁ x₂ x₃ y₁ y₂ y₃}
             (f₁ : x₂ ⇒ x₁) (f₂ : x₃ ⇒ x₂)
             (g₁ : y₂ ⇒ y₃) (g₂ : y₁ ⇒ y₂) →
             exp-fmor (f₁ ∘ f₂) (g₁ ∘ g₂) ≈ (exp-fmor f₂ g₁ ∘ exp-fmor f₁ g₂)
  exp-comp f₁ f₂ g₁ g₂ = begin
      lambda ((g₁ ∘ g₂) ∘ (eval ∘ (prod-m (id _) (f₁ ∘ f₂))))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (∘-cong ≈-refl (prod-m-cong id-left ≈-refl))) ⟩
      lambda ((g₁ ∘ g₂) ∘ (eval ∘ (prod-m (id _ ∘ id _) (f₁ ∘ f₂))))
    ≈⟨ lambda-cong (∘-cong ≈-refl (∘-cong ≈-refl (prod-m-comp _ _ _ _))) ⟩
      lambda ((g₁ ∘ g₂) ∘ (eval ∘ (prod-m (id _) f₁ ∘ prod-m (id _) f₂)))
    ≈⟨ lambda-cong (assoc _ _ _) ⟩
      lambda (g₁ ∘ (g₂ ∘ (eval ∘ (prod-m (id _) f₁ ∘ prod-m (id _) f₂))))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (∘-cong ≈-refl (assoc _ _ _))) ⟩
      lambda (g₁ ∘ (g₂ ∘ ((eval ∘ prod-m (id _) f₁) ∘ prod-m (id _) f₂)))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (assoc _ _ _)) ⟩
      lambda (g₁ ∘ ((g₂ ∘ (eval ∘ prod-m (id _) f₁)) ∘ prod-m (id _) f₂))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (∘-cong (eval-lambda _) ≈-refl)) ⟩
      lambda (g₁ ∘ ((eval ∘ prod-m (lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))) (id _)) ∘ prod-m (id _) f₂))
    ≈⟨ lambda-cong (∘-cong ≈-refl (assoc _ _ _)) ⟩
      lambda (g₁ ∘ (eval ∘ (prod-m (lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))) (id _) ∘ prod-m (id _) f₂)))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (∘-cong ≈-refl (prod-m-comp _ _ _ _))) ⟩
      lambda (g₁ ∘ (eval ∘ (prod-m (lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁)) ∘ id _) (id _ ∘ f₂))))
    ≈⟨ lambda-cong (∘-cong ≈-refl (∘-cong ≈-refl (prod-m-cong id-swap-sym id-swap))) ⟩
      lambda (g₁ ∘ (eval ∘ (prod-m (id _ ∘ lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))) (f₂ ∘ id _))))
    ≈⟨ lambda-cong (∘-cong ≈-refl (∘-cong ≈-refl (prod-m-comp _ _ _ _))) ⟩
      lambda (g₁ ∘ (eval ∘ (prod-m (id _) f₂ ∘ prod-m (lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))) (id _))))
    ≈˘⟨ lambda-cong (∘-cong ≈-refl (assoc _ _ _)) ⟩
      lambda (g₁ ∘ ((eval ∘ prod-m (id _) f₂) ∘ prod-m (lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))) (id _)))
    ≈˘⟨ lambda-cong (assoc _ _ _) ⟩
      lambda ((g₁ ∘ (eval ∘ prod-m (id _) f₂)) ∘ prod-m (lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))) (id _))
    ≈˘⟨ lambda-natural _ _ ⟩
      lambda (g₁ ∘ (eval ∘ prod-m (id _) f₂)) ∘ lambda (g₂ ∘ (eval ∘ prod-m (id _) f₁))
    ∎
    where open ≈-Reasoning isEquiv

  exp-preserves-iso : ∀ {x₁ x₂ y₁ y₂} → Iso x₁ x₂ → Iso y₁ y₂ → Iso (exp x₁ y₁) (exp x₂ y₂)
  exp-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.fwd = exp-fmor (x₁≅x₂ .Iso.bwd) (y₁≅y₂ .Iso.fwd)
  exp-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.bwd = exp-fmor (x₁≅x₂ .Iso.fwd) (y₁≅y₂ .Iso.bwd)
  exp-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.fwd∘bwd≈id =
    begin
      exp-fmor (x₁≅x₂ .Iso.bwd) (y₁≅y₂ .Iso.fwd) ∘ exp-fmor (x₁≅x₂ .Iso.fwd) (y₁≅y₂ .Iso.bwd)
    ≈⟨ isEquiv .IsEquivalence.sym (exp-comp _ _ _ _) ⟩
      exp-fmor (x₁≅x₂ .Iso.fwd ∘ x₁≅x₂ .Iso.bwd) (y₁≅y₂ .Iso.fwd ∘ y₁≅y₂ .Iso.bwd)
    ≈⟨ exp-cong (x₁≅x₂ .Iso.fwd∘bwd≈id) (y₁≅y₂ .Iso.fwd∘bwd≈id) ⟩
      exp-fmor (id _) (id _)
    ≈⟨ exp-id ⟩
      id _
    ∎ where open ≈-Reasoning isEquiv
  exp-preserves-iso x₁≅x₂ y₁≅y₂ .Iso.bwd∘fwd≈id =
    begin
      (exp-fmor (x₁≅x₂ .Iso.fwd) (y₁≅y₂ .Iso.bwd) ∘ exp-fmor (x₁≅x₂ .Iso.bwd) (y₁≅y₂ .Iso.fwd))
    ≈⟨ isEquiv .IsEquivalence.sym (exp-comp _ _ _ _) ⟩
      exp-fmor (x₁≅x₂ .Iso.bwd ∘ x₁≅x₂ .Iso.fwd) (y₁≅y₂ .Iso.bwd ∘ y₁≅y₂ .Iso.fwd)
    ≈⟨ exp-cong (x₁≅x₂ .Iso.bwd∘fwd≈id) (y₁≅y₂ .Iso.bwd∘fwd≈id) ⟩
      exp-fmor (id _) (id _)
    ≈⟨ exp-id ⟩
      id _
    ∎ where open ≈-Reasoning isEquiv

record HasBooleans {o m e} (𝒞 : Category o m e) (T : HasTerminal 𝒞) (P : HasProducts 𝒞) : Set (o ⊔ m ⊔ e) where
  open Category 𝒞
  open HasTerminal T renaming (witness to terminal)
  open HasProducts P
  field
    Bool : obj
    True False : terminal ⇒ Bool
    cond : ∀ {x y} → x ⇒ y → x ⇒ y → prod x Bool ⇒ y

module _ {o m e} {𝒞 : Category o m e} (T : HasTerminal 𝒞) {P : HasProducts 𝒞} (C : HasStrongCoproducts 𝒞 P) where

  open Category 𝒞
  open HasTerminal T renaming (witness to terminal)
  open HasProducts P
  open HasStrongCoproducts C
  open HasBooleans

  strong-coproducts→booleans : HasBooleans 𝒞 T P
  strong-coproducts→booleans .Bool = coprod terminal terminal
  strong-coproducts→booleans .True = in₁
  strong-coproducts→booleans .False = in₂
  strong-coproducts→booleans .cond f g = copair (f ∘ p₁) (g ∘ p₁)

module _ {o m e} {𝒞 : Category o m e} (T : HasTerminal 𝒞) {P : HasProducts 𝒞} (CP : HasCoproducts 𝒞) (E : HasExponentials 𝒞 P) where

  open Category 𝒞
  open HasProducts P
  open HasCoproducts CP
  open HasTerminal T renaming (witness to terminal)
  open HasExponentials E
  open HasBooleans

  coproducts+exp→booleans : HasBooleans 𝒞 T P
  coproducts+exp→booleans .Bool = coprod terminal terminal
  coproducts+exp→booleans .True = in₁
  coproducts+exp→booleans .False = in₂
  coproducts+exp→booleans .cond f g =
    eval ∘ (prod-m (copair (lambda (f ∘ p₂)) (lambda (g ∘ p₂))) (id _) ∘ pair p₂ p₁)

-- Any CCC has strong coproducts.
ccc→strong-coproducts : ∀ {o m e} {𝒞 : Category o m e} {P : HasProducts 𝒞}
                        → HasCoproducts 𝒞 → HasExponentials 𝒞 P → HasStrongCoproducts 𝒞 P
ccc→strong-coproducts {𝒞 = 𝒞} {P = P} CP E = strongCoproducts
  where
    open Category 𝒞
    open HasProducts P
    open HasCoproducts CP
    open HasExponentials E

    lambda' : ∀ {w x y} → prod w x ⇒ y → x ⇒ exp w y
    lambda' f = lambda (f ∘ swap)

    pair-via-swap : ∀ {w x y} (h : x ⇒ y) → (prod-m h (id _) ∘ swap {w} {x}) ≈ pair (h ∘ p₂) p₁
    pair-via-swap h = begin
        pair (h ∘ p₁) (id _ ∘ p₂) ∘ pair p₂ p₁
      ≈⟨ pair-natural _ _ _ ⟩
        pair ((h ∘ p₁) ∘ pair p₂ p₁) ((id _ ∘ p₂) ∘ pair p₂ p₁)
      ≈⟨ pair-cong (assoc _ _ _) (assoc _ _ _) ⟩
        pair (h ∘ (p₁ ∘ pair p₂ p₁)) (id _ ∘ (p₂ ∘ pair p₂ p₁))
      ≈⟨ pair-cong (∘-cong ≈-refl (pair-p₁ _ _)) (∘-cong ≈-refl (pair-p₂ _ _)) ⟩
        pair (h ∘ p₂) (id _ ∘ p₁)
      ≈⟨ pair-cong ≈-refl id-left ⟩
        pair (h ∘ p₂) p₁
      ∎ where open ≈-Reasoning isEquiv

    eval-lambda' : ∀ {w x y} (f : prod w x ⇒ y) → eval ∘ pair (lambda' f ∘ p₂) p₁ ≈ f
    eval-lambda' f = begin
        eval ∘ pair (lambda (f ∘ swap) ∘ p₂) p₁
      ≈˘⟨ ∘-cong ≈-refl (pair-via-swap (lambda (f ∘ swap))) ⟩
        eval ∘ (prod-m (lambda (f ∘ swap)) (id _) ∘ swap)
      ≈˘⟨ assoc _ _ _ ⟩
        (eval ∘ prod-m (lambda (f ∘ swap)) (id _)) ∘ swap
      ≈⟨ ∘-cong (eval-lambda (f ∘ swap)) ≈-refl ⟩
        (f ∘ swap) ∘ swap
      ≈⟨ assoc _ _ _ ⟩
        f ∘ (swap ∘ swap)
      ≈⟨ ∘-cong ≈-refl swap-involutive ⟩
        f ∘ id _
      ≈⟨ id-right ⟩
        f
      ∎ where open ≈-Reasoning isEquiv

    lambda'-ext : ∀ {w x y} (f : x ⇒ exp w y) → lambda' (eval ∘ pair (f ∘ p₂) p₁) ≈ f
    lambda'-ext f = begin
        lambda ((eval ∘ pair (f ∘ p₂) p₁) ∘ swap)
      ≈⟨ lambda-cong (assoc _ _ _) ⟩
        lambda (eval ∘ (pair (f ∘ p₂) p₁ ∘ swap))
      ≈⟨ lambda-cong (∘-cong ≈-refl (pair-natural _ _ _)) ⟩
        lambda (eval ∘ pair ((f ∘ p₂) ∘ swap) (p₁ ∘ swap))
      ≈⟨ lambda-cong (∘-cong ≈-refl (pair-cong (assoc _ _ _) (pair-p₁ _ _))) ⟩
        lambda (eval ∘ pair (f ∘ (p₂ ∘ swap)) p₂)
      ≈⟨ lambda-cong (∘-cong ≈-refl (pair-cong (∘-cong ≈-refl (pair-p₂ _ _)) ≈-refl)) ⟩
        lambda (eval ∘ pair (f ∘ p₁) p₂)
      ≈˘⟨ lambda-cong (∘-cong ≈-refl (pair-cong ≈-refl id-left)) ⟩
        lambda (eval ∘ pair (f ∘ p₁) (id _ ∘ p₂))
      ≈⟨ lambda-ext f ⟩
        f
      ∎ where open ≈-Reasoning isEquiv

    swap-shape : ∀ {w x x'} (j : x' ⇒ x) →
                 pair (p₁ {w} {x'}) (j ∘ p₂) ∘ swap {x'} {w} ≈ swap {x} {w} ∘ prod-m j (id w)
    swap-shape j = begin
        pair p₁ (j ∘ p₂) ∘ pair p₂ p₁
      ≈⟨ pair-natural _ _ _ ⟩
        pair (p₁ ∘ pair p₂ p₁) ((j ∘ p₂) ∘ pair p₂ p₁)
      ≈⟨ pair-cong (pair-p₁ _ _) (assoc _ _ _) ⟩
        pair p₂ (j ∘ (p₂ ∘ pair p₂ p₁))
      ≈⟨ pair-cong ≈-refl (∘-cong ≈-refl (pair-p₂ _ _)) ⟩
        pair p₂ (j ∘ p₁)
      ≈˘⟨ pair-cong id-left ≈-refl ⟩
        pair (id _ ∘ p₂) (j ∘ p₁)
      ≈˘⟨ pair-cong (pair-p₂ _ _) (pair-p₁ _ _) ⟩
        pair (p₂ ∘ pair (j ∘ p₁) (id _ ∘ p₂)) (p₁ ∘ pair (j ∘ p₁) (id _ ∘ p₂))
      ≈˘⟨ pair-natural _ _ _ ⟩
        pair p₂ p₁ ∘ pair (j ∘ p₁) (id _ ∘ p₂)
      ∎ where open ≈-Reasoning isEquiv

    lambda'-natural : ∀ {w x x' y} (j : x' ⇒ x) (h : prod w x ⇒ y) →
                      lambda' (h ∘ pair p₁ (j ∘ p₂)) ≈ (lambda' h ∘ j)
    lambda'-natural j h = begin
        lambda ((h ∘ pair p₁ (j ∘ p₂)) ∘ swap)
      ≈⟨ lambda-cong (assoc _ _ _) ⟩
        lambda (h ∘ (pair p₁ (j ∘ p₂) ∘ swap))
      ≈⟨ lambda-cong (∘-cong ≈-refl (swap-shape j)) ⟩
        lambda (h ∘ (swap ∘ prod-m j (id _)))
      ≈˘⟨ lambda-cong (assoc _ _ _) ⟩
        lambda ((h ∘ swap) ∘ prod-m j (id _))
      ≈˘⟨ lambda-natural _ _ ⟩
        lambda (h ∘ swap) ∘ j
      ∎ where open ≈-Reasoning isEquiv

    strong-copair : ∀ {w x y z} → prod w x ⇒ z → prod w y ⇒ z → prod w (coprod x y) ⇒ z
    strong-copair f g = eval ∘ pair (copair (lambda' f) (lambda' g) ∘ p₂) p₁

    strong-copair-cong : ∀ {w x y z} {f₁ f₂ : prod w x ⇒ z} {g₁ g₂ : prod w y ⇒ z} →
                         f₁ ≈ f₂ → g₁ ≈ g₂ → strong-copair f₁ g₁ ≈ strong-copair f₂ g₂
    strong-copair-cong f₁≈f₂ g₁≈g₂ =
      ∘-cong ≈-refl (pair-cong (∘-cong (copair-cong (lambda-cong (∘-cong f₁≈f₂ ≈-refl))
                                                    (lambda-cong (∘-cong g₁≈g₂ ≈-refl))) ≈-refl) ≈-refl)

    strong-copair-in₁ : ∀ {w x y z} (f : prod w x ⇒ z) (g : prod w y ⇒ z) →
                        (strong-copair f g ∘ pair p₁ (in₁ ∘ p₂)) ≈ f
    strong-copair-in₁ f g = begin
        (eval ∘ pair (copair (lambda' f) (lambda' g) ∘ p₂) p₁) ∘ pair p₁ (in₁ ∘ p₂)
      ≈⟨ assoc _ _ _ ⟩
        eval ∘ (pair (copair (lambda' f) (lambda' g) ∘ p₂) p₁ ∘ pair p₁ (in₁ ∘ p₂))
      ≈⟨ ∘-cong ≈-refl (pair-natural _ _ _) ⟩
        eval ∘ pair ((copair (lambda' f) (lambda' g) ∘ p₂) ∘ pair p₁ (in₁ ∘ p₂)) (p₁ ∘ pair p₁ (in₁ ∘ p₂))
      ≈⟨ ∘-cong ≈-refl (pair-cong (assoc _ _ _) (pair-p₁ _ _)) ⟩
        eval ∘ pair (copair (lambda' f) (lambda' g) ∘ (p₂ ∘ pair p₁ (in₁ ∘ p₂))) p₁
      ≈⟨ ∘-cong ≈-refl (pair-cong (∘-cong ≈-refl (pair-p₂ _ _)) ≈-refl) ⟩
        eval ∘ pair (copair (lambda' f) (lambda' g) ∘ (in₁ ∘ p₂)) p₁
      ≈˘⟨ ∘-cong ≈-refl (pair-cong (assoc _ _ _) ≈-refl) ⟩
        eval ∘ pair ((copair (lambda' f) (lambda' g) ∘ in₁) ∘ p₂) p₁
      ≈⟨ ∘-cong ≈-refl (pair-cong (∘-cong (copair-in₁ _ _) ≈-refl) ≈-refl) ⟩
        eval ∘ pair (lambda' f ∘ p₂) p₁
      ≈⟨ eval-lambda' f ⟩
        f
      ∎ where open ≈-Reasoning isEquiv

    strong-copair-in₂ : ∀ {w x y z} (f : prod w x ⇒ z) (g : prod w y ⇒ z) →
                        (strong-copair f g ∘ pair p₁ (in₂ ∘ p₂)) ≈ g
    strong-copair-in₂ f g = begin
        (eval ∘ pair (copair (lambda' f) (lambda' g) ∘ p₂) p₁) ∘ pair p₁ (in₂ ∘ p₂)
      ≈⟨ assoc _ _ _ ⟩
        eval ∘ (pair (copair (lambda' f) (lambda' g) ∘ p₂) p₁ ∘ pair p₁ (in₂ ∘ p₂))
      ≈⟨ ∘-cong ≈-refl (pair-natural _ _ _) ⟩
        eval ∘ pair ((copair (lambda' f) (lambda' g) ∘ p₂) ∘ pair p₁ (in₂ ∘ p₂)) (p₁ ∘ pair p₁ (in₂ ∘ p₂))
      ≈⟨ ∘-cong ≈-refl (pair-cong (assoc _ _ _) (pair-p₁ _ _)) ⟩
        eval ∘ pair (copair (lambda' f) (lambda' g) ∘ (p₂ ∘ pair p₁ (in₂ ∘ p₂))) p₁
      ≈⟨ ∘-cong ≈-refl (pair-cong (∘-cong ≈-refl (pair-p₂ _ _)) ≈-refl) ⟩
        eval ∘ pair (copair (lambda' f) (lambda' g) ∘ (in₂ ∘ p₂)) p₁
      ≈˘⟨ ∘-cong ≈-refl (pair-cong (assoc _ _ _) ≈-refl) ⟩
        eval ∘ pair ((copair (lambda' f) (lambda' g) ∘ in₂) ∘ p₂) p₁
      ≈⟨ ∘-cong ≈-refl (pair-cong (∘-cong (copair-in₂ _ _) ≈-refl) ≈-refl) ⟩
        eval ∘ pair (lambda' g ∘ p₂) p₁
      ≈⟨ eval-lambda' g ⟩
        g
      ∎ where open ≈-Reasoning isEquiv

    strong-copair-ext : ∀ {w x y z} (h : prod w (coprod x y) ⇒ z) →
                        strong-copair (h ∘ pair p₁ (in₁ ∘ p₂)) (h ∘ pair p₁ (in₂ ∘ p₂)) ≈ h
    strong-copair-ext h = begin
        eval ∘ pair (copair (lambda' (h ∘ pair p₁ (in₁ ∘ p₂))) (lambda' (h ∘ pair p₁ (in₂ ∘ p₂))) ∘ p₂) p₁
      ≈⟨ ∘-cong ≈-refl (pair-cong (∘-cong (copair-cong (lambda'-natural in₁ h) (lambda'-natural in₂ h)) ≈-refl) ≈-refl) ⟩
        eval ∘ pair (copair (lambda' h ∘ in₁) (lambda' h ∘ in₂) ∘ p₂) p₁
      ≈⟨ ∘-cong ≈-refl (pair-cong (∘-cong (copair-ext _) ≈-refl) ≈-refl) ⟩
        eval ∘ pair (lambda' h ∘ p₂) p₁
      ≈⟨ eval-lambda' h ⟩
        h
      ∎ where open ≈-Reasoning isEquiv

    strongCoproducts : HasStrongCoproducts 𝒞 P
    strongCoproducts .HasStrongCoproducts.coprod = coprod
    strongCoproducts .HasStrongCoproducts.in₁ = in₁
    strongCoproducts .HasStrongCoproducts.in₂ = in₂
    strongCoproducts .HasStrongCoproducts.copair = strong-copair
    strongCoproducts .HasStrongCoproducts.copair-cong = strong-copair-cong
    strongCoproducts .HasStrongCoproducts.copair-in₁ = strong-copair-in₁
    strongCoproducts .HasStrongCoproducts.copair-in₂ = strong-copair-in₂
    strongCoproducts .HasStrongCoproducts.copair-ext = strong-copair-ext
