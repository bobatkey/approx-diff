{-# OPTIONS --prop --postfix-projections --safe #-}

module fam where

open import Level using (_⊔_; suc; lift)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
import Relation.Binary.PropositionalEquality as ≡
open ≡ using (_≡_)
open import Data.Product using (_×_; _,_; Σ-syntax)
open import prop using (_,_; tt; ∃ₚ; ⟪_⟫; ⊥-elim)
open import prop-setoid
  using (IsEquivalence; Setoid; 𝟙; +-setoid; ⊗-setoid; idS; _∘S_; module ≈-Reasoning)
  renaming (_⇒_ to _⇒s_; _≃m_ to _≈s_; ≃m-isEquivalence to ≈s-isEquivalence)
open import categories
  using (Category; HasTerminal; IsTerminal; HasInitial; IsInitial; HasCoproducts; HasProducts; HasStrongCoproducts; setoid→category)
open import setoid-cat using (Setoid-products)
open import indexed-family
  using (Fam; _⇒f_; idf; _∘f_; ∘f-cong; _≃f_; ≃f-isEquivalence; ≃f-id-left; ≃f-assoc;
         _[_]; reindex-≈; reindex-≈-refl; reindex-≈-trans; reindex-id; reindex-comp; reindex-f;
         reindex-comp-≈; reindex-f-comp; reindex-f-cong; reindex-sq;
         reindex-id-left; reindex-id-right; reindex-id-natural; reindex-assoc; reindex-comp-natural;
         constantFam)

open IsEquivalence

-- Categories of Families, a special case of the Grothendieck
-- construction
--
-- FIXME: re-do this in terms of displayed categories
--
-- FIXME: try to re-do as much as possible in terms of reindexing, so
-- it can be used for any indexed category
module CategoryOfFamilies {o m e} os es (𝒞 : Category o m e) where

  open Fam public

  record Obj : Set (o ⊔ m ⊔ e ⊔ suc es ⊔ suc os) where
    no-eta-equality
    field
      idx : Setoid os es
      fam : Fam idx 𝒞
  open Obj

  record Mor (X Y : Obj) : Set (os ⊔ es ⊔ m ⊔ e) where
    no-eta-equality
    field
      idxf : X .idx ⇒s Y .idx
      famf : X .fam ⇒f (Y .fam [ idxf ])
  open Mor

  record _≃_ {X Y : Obj} (f g : Mor X Y) : Prop (os ⊔ es ⊔ m ⊔ e) where
    no-eta-equality
    field
      idxf-eq : f .idxf ≈s g .idxf
      famf-eq : (reindex-≈ _ _ idxf-eq ∘f f .famf) ≃f g .famf
  open _≃_

  ≃f-refl : ∀ {A : Setoid os es} {x y : Fam A 𝒞} {f : x ⇒f y} → f ≃f f
  ≃f-refl = ≃f-isEquivalence .refl

  ≃-isEquivalence : ∀ {X Y} → IsEquivalence (_≃_ {X} {Y})
  ≃-isEquivalence .refl .idxf-eq = ≈s-isEquivalence .refl
  ≃-isEquivalence {X} {Y} .refl {f} .famf-eq =
    begin
      reindex-≈ (f .idxf) (f .idxf) (≈s-isEquivalence .refl) ∘f f .famf
    ≈⟨ ∘f-cong (reindex-≈-refl (f .idxf)) ≃f-refl ⟩
      idf (Y .fam [ f .idxf ]) ∘f f .famf
    ≈⟨ ≃f-id-left ⟩
      f .famf
    ∎ where open ≈-Reasoning ≃f-isEquivalence
  ≃-isEquivalence .sym f≈g .idxf-eq = ≈s-isEquivalence .sym (f≈g .idxf-eq)
  ≃-isEquivalence {X} {Y} .sym {f}{g} f≈g .famf-eq =
    begin
      reindex-≈ (g .idxf) (f .idxf) (≈s-isEquivalence .sym (f≈g .idxf-eq)) ∘f g .famf
    ≈⟨ ∘f-cong (≃f-isEquivalence .refl {reindex-≈ (g .idxf) (f .idxf) (≈s-isEquivalence .sym (f≈g .idxf-eq))}) (≃f-isEquivalence .sym (f≈g .famf-eq)) ⟩
      reindex-≈ (g .idxf) (f .idxf) (≈s-isEquivalence .sym (f≈g .idxf-eq)) ∘f (reindex-≈ (f .idxf) (g .idxf) (f≈g .idxf-eq) ∘f f .famf)
    ≈⟨ ≃f-isEquivalence .sym (≃f-assoc _ _ _) ⟩
      (reindex-≈ (g .idxf) (f .idxf) (≈s-isEquivalence .sym (f≈g .idxf-eq)) ∘f reindex-≈ (f .idxf) (g .idxf) (f≈g .idxf-eq)) ∘f f .famf
    ≈⟨ ∘f-cong (≃f-isEquivalence .sym (reindex-≈-trans _ _)) ≃f-refl ⟩
      reindex-≈ (f .idxf) _ (≈s-isEquivalence .refl) ∘f f .famf
    ≈⟨ ∘f-cong (reindex-≈-refl (f .idxf)) ≃f-refl ⟩
      idf (Y .fam [ f .idxf ]) ∘f f .famf
    ≈⟨ ≃f-id-left ⟩
      f .famf
    ∎ where open ≈-Reasoning ≃f-isEquivalence
  ≃-isEquivalence .trans f≈g g≈h .idxf-eq = ≈s-isEquivalence .trans (f≈g .idxf-eq) (g≈h .idxf-eq)
  ≃-isEquivalence {X} {Y} .trans {f}{g}{h} f≈g g≈h .famf-eq =
    begin
      reindex-≈ (f .idxf) (h .idxf) _ ∘f f .famf
    ≈⟨ ∘f-cong (reindex-≈-trans (f≈g .idxf-eq) (g≈h .idxf-eq)) ≃f-refl ⟩
      (reindex-≈ _ _ (g≈h .idxf-eq) ∘f reindex-≈ _ _ (f≈g .idxf-eq)) ∘f f .famf
    ≈⟨ ≃f-assoc _ _ _ ⟩
      reindex-≈ _ _ (g≈h .idxf-eq) ∘f (reindex-≈ _ _ (f≈g .idxf-eq) ∘f f .famf)
    ≈⟨ ∘f-cong ≃f-refl (f≈g .famf-eq) ⟩
      reindex-≈ _ _ (g≈h .idxf-eq) ∘f g .famf
    ≈⟨ g≈h .famf-eq ⟩
      h .famf
    ∎ where open ≈-Reasoning ≃f-isEquivalence

  module _ where

    open Category 𝒞

    Mor-id : ∀ X → Mor X X
    Mor-id X .idxf = idS _
    Mor-id X .famf = reindex-id

    Mor-∘ : ∀ {X Y Z} → Mor Y Z → Mor X Y → Mor X Z
    Mor-∘ f g .idxf = f .idxf ∘S g .idxf
    Mor-∘ f g .famf = reindex-comp ∘f (reindex-f (g .idxf) (f .famf) ∘f (g .famf))

    open _≃_

    Mor-∘-cong : ∀ {X Y Z}{f₁ f₂ : Mor Y Z}{g₁ g₂ : Mor X Y} → f₁ ≃ f₂ → g₁ ≃ g₂ → Mor-∘ f₁ g₁ ≃ Mor-∘ f₂ g₂
    Mor-∘-cong f₁≃f₂ g₁≃g₂ .idxf-eq = prop-setoid.∘S-cong (f₁≃f₂ .idxf-eq) (g₁≃g₂ .idxf-eq)
    Mor-∘-cong {X}{Y}{Z} {f₁}{f₂}{g₁}{g₂} f₁≃f₂ g₁≃g₂ .famf-eq =
      begin
        reindex-≈ _ _ _ ∘f (reindex-comp ∘f (reindex-f (g₁ .idxf) (f₁ .famf) ∘f g₁ .famf))
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        (reindex-≈ _ _ _ ∘f reindex-comp) ∘f (reindex-f (g₁ .idxf) (f₁ .famf) ∘f g₁ .famf)
      ≈⟨ ∘f-cong (reindex-comp-≈ (Z .fam) (f₁≃f₂ .idxf-eq) (g₁≃g₂ .idxf-eq)) ≃f-refl ⟩
        (reindex-comp ∘f (reindex-≈ _ _ _ ∘f reindex-f _ (reindex-≈ _ _ _))) ∘f (reindex-f (g₁ .idxf) (f₁ .famf) ∘f g₁ .famf)
      ≈⟨ ≃f-assoc _ _ _ ⟩
        reindex-comp ∘f ((reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f reindex-f _ (reindex-≈ _ _ (f₁≃f₂ .idxf-eq))) ∘f (reindex-f (g₁ .idxf) (f₁ .famf) ∘f g₁ .famf))
      ≈⟨ ∘f-cong ≃f-refl (≃f-assoc _ _ _) ⟩
        reindex-comp ∘f (reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f (reindex-f _ (reindex-≈ _ _ (f₁≃f₂ .idxf-eq)) ∘f (reindex-f (g₁ .idxf) (f₁ .famf) ∘f g₁ .famf)))
      ≈˘⟨ ∘f-cong ≃f-refl (∘f-cong ≃f-refl (≃f-assoc _ _ _)) ⟩
        reindex-comp ∘f (reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f ((reindex-f _ (reindex-≈ _ _ (f₁≃f₂ .idxf-eq)) ∘f reindex-f (g₁ .idxf) (f₁ .famf)) ∘f g₁ .famf))
      ≈⟨ ∘f-cong ≃f-refl (∘f-cong ≃f-refl (∘f-cong (reindex-f-comp _ _) ≃f-refl)) ⟩
        reindex-comp ∘f (reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f (reindex-f _ (reindex-≈ _ _ (f₁≃f₂ .idxf-eq) ∘f f₁ .famf) ∘f g₁ .famf))
      ≈⟨ ∘f-cong ≃f-refl (∘f-cong ≃f-refl (∘f-cong (reindex-f-cong (f₁≃f₂ .famf-eq)) ≃f-refl)) ⟩
        reindex-comp ∘f (reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f (reindex-f _ (f₂ .famf) ∘f g₁ .famf))
      ≈˘⟨ ∘f-cong ≃f-refl (≃f-assoc _ _ _) ⟩
        reindex-comp ∘f ((reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f reindex-f _ (f₂ .famf)) ∘f g₁ .famf)
      ≈˘⟨ ∘f-cong ≃f-refl (∘f-cong (reindex-sq _ _) ≃f-refl) ⟩
        reindex-comp ∘f ((reindex-f _ (f₂ .famf) ∘f reindex-≈ _ _ (g₁≃g₂ .idxf-eq)) ∘f g₁ .famf)
      ≈⟨ ∘f-cong ≃f-refl (≃f-assoc _ _ _) ⟩
        reindex-comp ∘f (reindex-f _ (f₂ .famf) ∘f (reindex-≈ _ _ (g₁≃g₂ .idxf-eq) ∘f g₁ .famf))
      ≈⟨ ∘f-cong ≃f-refl (∘f-cong ≃f-refl (g₁≃g₂ .famf-eq)) ⟩
        reindex-comp ∘f (reindex-f (g₂ .idxf) (f₂ .famf) ∘f g₂ .famf)
      ∎
      where open ≈-Reasoning ≃f-isEquivalence

  module _ where
    open Category
    open IsEquivalence
    private module 𝒞 = Category 𝒞

    cat : Category (o ⊔ m ⊔ e ⊔ suc es ⊔ suc os) (os ⊔ es ⊔ m ⊔ e) (e ⊔ es ⊔ m ⊔ os)
    cat .obj = Obj
    cat ._⇒_ = Mor
    cat ._≈_ = _≃_
    cat .isEquiv = ≃-isEquivalence
    cat .id = Mor-id
    cat ._∘_ = Mor-∘
    cat .∘-cong = Mor-∘-cong
    cat .id-left .idxf-eq = prop-setoid.id-left
    cat .id-left {X} {Y} {f} .famf-eq = begin
        reindex-≈ (idS (Y .idx) ∘S f .idxf) (f .idxf) _ ∘f (reindex-comp ∘f (reindex-f (f .idxf) reindex-id ∘f f .famf))
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        (reindex-≈ (idS (Y .idx) ∘S f .idxf) (f .idxf) _ ∘f reindex-comp) ∘f (reindex-f (f .idxf) reindex-id ∘f f .famf)
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        ((reindex-≈ (idS (Y .idx) ∘S f .idxf) (f .idxf) _ ∘f reindex-comp) ∘f reindex-f (f .idxf) reindex-id) ∘f f .famf
      ≈⟨ ∘f-cong (reindex-id-left (f .idxf)) ≃f-refl ⟩
        idf _ ∘f f .famf
      ≈⟨ ≃f-id-left ⟩
        f .famf
      ∎
      where open ≈-Reasoning ≃f-isEquivalence
    cat .id-right .idxf-eq = prop-setoid.id-right
    cat .id-right {X}{Y}{f} .famf-eq = begin
        reindex-≈ (f .idxf ∘S idS (X .idx)) (f .idxf) _ ∘f (reindex-comp ∘f (reindex-f (idS (X .idx)) (f .famf) ∘f reindex-id))
      ≈⟨ ∘f-cong ≃f-refl (∘f-cong ≃f-refl (reindex-id-natural (f .famf))) ⟩
        reindex-≈ (f .idxf ∘S idS (X .idx)) (f .idxf) _ ∘f (reindex-comp ∘f (reindex-id ∘f f .famf))
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        (reindex-≈ (f .idxf ∘S idS (X .idx)) (f .idxf) _ ∘f reindex-comp) ∘f (reindex-id ∘f f .famf)
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        ((reindex-≈ (f .idxf ∘S idS (X .idx)) (f .idxf) _ ∘f reindex-comp) ∘f reindex-id) ∘f f .famf
      ≈⟨ ∘f-cong (reindex-id-right (f .idxf)) ≃f-refl ⟩
        idf _ ∘f f .famf
      ≈⟨ ≃f-id-left ⟩
        f .famf
      ∎ where open ≈-Reasoning ≃f-isEquivalence
    cat .assoc f g h .idxf-eq = prop-setoid.assoc (f .idxf) (g .idxf) (h .idxf)
    cat .assoc {W}{X}{Y}{Z} f g h .famf-eq = begin
        reindex-≈ ((f .idxf ∘S g .idxf) ∘S h .idxf) (f .idxf ∘S (g .idxf ∘S h .idxf)) _ ∘f (reindex-comp ∘f (reindex-f (h .idxf) (reindex-comp ∘f (reindex-f (g .idxf) (f .famf) ∘f g .famf)) ∘f h .famf))
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        (reindex-≈ ((f .idxf ∘S g .idxf) ∘S h .idxf) (f .idxf ∘S (g .idxf ∘S h .idxf)) _ ∘f reindex-comp) ∘f ((reindex-f (h .idxf) (reindex-comp ∘f (reindex-f (g .idxf) (f .famf) ∘f g .famf))) ∘f h .famf)
      ≈˘⟨ ≃f-assoc _ _ _ ⟩
        ((reindex-≈ ((f .idxf ∘S g .idxf) ∘S h .idxf) (f .idxf ∘S (g .idxf ∘S h .idxf)) _ ∘f reindex-comp) ∘f (reindex-f (h .idxf) (reindex-comp ∘f (reindex-f (g .idxf) (f .famf) ∘f g .famf)))) ∘f h .famf
      ≈˘⟨ ∘f-cong (∘f-cong ≃f-refl (reindex-f-comp _ _)) ≃f-refl ⟩
        ((reindex-≈ ((f .idxf ∘S g .idxf) ∘S h .idxf) (f .idxf ∘S (g .idxf ∘S h .idxf)) _ ∘f reindex-comp) ∘f (reindex-f (h .idxf) reindex-comp ∘f reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf) ∘f g .famf))) ∘f h .famf
      ≈˘⟨ ∘f-cong (≃f-assoc _ _ _) ≃f-refl ⟩
        (((reindex-≈ ((f .idxf ∘S g .idxf) ∘S h .idxf) (f .idxf ∘S (g .idxf ∘S h .idxf)) _ ∘f reindex-comp) ∘f reindex-f (h .idxf) reindex-comp) ∘f reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf) ∘f g .famf)) ∘f h .famf
      ≈⟨ ∘f-cong (∘f-cong (reindex-assoc _ _ _) ≃f-refl) ≃f-refl ⟩
        ((reindex-comp ∘f reindex-comp) ∘f reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf) ∘f g .famf)) ∘f h .famf
      ≈˘⟨ ∘f-cong (∘f-cong ≃f-refl (reindex-f-comp _ _)) ≃f-refl ⟩
        ((reindex-comp ∘f reindex-comp) ∘f (reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf)) ∘f reindex-f (h .idxf) (g .famf))) ∘f h .famf
      ≈⟨ ∘f-cong (≃f-assoc _ _ _) ≃f-refl ⟩
        (reindex-comp ∘f (reindex-comp ∘f (reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf)) ∘f reindex-f (h .idxf) (g .famf)))) ∘f h .famf
      ≈⟨ ≃f-assoc _ _ _ ⟩
        reindex-comp ∘f (((reindex-comp ∘f (reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf)) ∘f reindex-f (h .idxf) (g .famf)))) ∘f h .famf)
      ≈˘⟨ ∘f-cong ≃f-refl (∘f-cong (≃f-assoc _ _ _) ≃f-refl) ⟩
        reindex-comp ∘f (((reindex-comp ∘f reindex-f (h .idxf) (reindex-f (g .idxf) (f .famf))) ∘f reindex-f (h .idxf) (g .famf)) ∘f h .famf)
      ≈⟨ ∘f-cong ≃f-refl (∘f-cong (∘f-cong (reindex-comp-natural _ _ _) ≃f-refl) ≃f-refl) ⟩
        reindex-comp ∘f (((reindex-f (g .idxf ∘S h .idxf) (f .famf) ∘f reindex-comp) ∘f reindex-f (h .idxf) (g .famf)) ∘f h .famf)
      ≈⟨ ∘f-cong ≃f-refl (≃f-assoc _ _ _) ⟩
        reindex-comp ∘f ((reindex-f (g .idxf ∘S h .idxf) (f .famf) ∘f reindex-comp) ∘f (reindex-f (h .idxf) (g .famf) ∘f h .famf))
      ≈⟨ ∘f-cong ≃f-refl (≃f-assoc _ _ _) ⟩
        reindex-comp ∘f (reindex-f (g .idxf ∘S h .idxf) (f .famf) ∘f (reindex-comp ∘f (reindex-f (h .idxf) (g .famf) ∘f h .famf)))
      ∎  where open ≈-Reasoning ≃f-isEquivalence

  -- Simple objects, where there is no dependency
  module _ where
    open Category 𝒞

    simple[_,_] : Setoid _ _ → obj → Obj
    simple[ A , x ] .idx = A
    simple[ A , x ] .fam = constantFam A 𝒞 x

    simplef[_,_] : ∀ {A B x y} → A ⇒s B → x ⇒ y → Mor simple[ A , x ] simple[ B , y ]
    simplef[ f , g ] .idxf = f
    simplef[ f , g ] .famf ._⇒f_.transf x = g
    simplef[ f , g ] .famf ._⇒f_.natural _ = ≈-sym id-swap

    -- FIXME: simple is a functor and preserves products

  -- The category of families always has an initial object: the family over the empty index.
  initial : HasInitial cat
  initial .HasInitial.witness .idx = prop-setoid.𝟘
  initial .HasInitial.witness .fam .fm (lift ())
  initial .HasInitial.witness .fam .subst {lift ()}
  initial .HasInitial.witness .fam .refl* {lift ()}
  initial .HasInitial.witness .fam .trans* {lift ()}
  initial .HasInitial.is-initial .IsInitial.from-initial .idxf = prop-setoid.from-𝟘
  initial .HasInitial.is-initial .IsInitial.from-initial .famf ._⇒f_.transf (lift ())
  initial .HasInitial.is-initial .IsInitial.from-initial .famf ._⇒f_.natural {lift ()}
  initial .HasInitial.is-initial .IsInitial.from-initial-ext f .idxf-eq = prop-setoid.from-𝟘-unique _ _
  initial .HasInitial.is-initial .IsInitial.from-initial-ext f .famf-eq ._≃f_.transf-eq {lift ()}

  -- If 𝒞 has a terminal object, then so does the category of families
  module _ (T : HasTerminal 𝒞) where
    open HasTerminal hiding (to-terminal-unique)
    open IsTerminal
    open IsEquivalence

    -- FIXME: try to do this without breaking the abstraction of
    -- Fam(X). Need to know that every fibre of the indexed category
    -- has a terminal object, and that reindexing preserves them.
    terminal : HasTerminal cat
    terminal .witness = simple[ 𝟙 , T .witness ]
    terminal .is-terminal .to-terminal .idxf = prop-setoid.to-𝟙
    terminal .is-terminal .to-terminal .famf ._⇒f_.transf _ = T .is-terminal .to-terminal
    terminal .is-terminal .to-terminal .famf ._⇒f_.natural _ = to-terminal-unique (T .is-terminal) _ _
    terminal .is-terminal .to-terminal-ext f .idxf-eq = prop-setoid.to-𝟙-unique _ _
    terminal .is-terminal .to-terminal-ext f .famf-eq ._≃f_.transf-eq = to-terminal-unique (T .is-terminal) _ _

  -- This category always has coproducts, because it is the free
  -- co-product completion.
  module _ where

    open Category 𝒞
    open HasCoproducts
    open IsEquivalence
    open _⇒f_
    open _≃f_

    -- The two-element instance of the set-indexed coproducts below, kept as the
    -- ⊎-indexed substrate for the (currently finite-only) HasStrongCoproducts.
    coproducts : HasCoproducts cat
    coproducts .coprod X Y .idx = +-setoid (X .idx) (Y .idx)
    coproducts .coprod X Y .fam .fm (inj₁ x) = X .fam .fm x
    coproducts .coprod X Y .fam .fm (inj₂ y) = Y .fam .fm y
    coproducts .coprod X Y .fam .subst {inj₁ x} {inj₁ x₁} = X .fam .subst
    coproducts .coprod X Y .fam .subst {inj₂ y} {inj₂ y₁} = Y .fam .subst
    coproducts .coprod X Y .fam .refl* {inj₁ x} = X .fam .refl*
    coproducts .coprod X Y .fam .refl* {inj₂ y} = Y .fam .refl*
    coproducts .coprod X Y .fam .trans* {inj₁ x} {inj₁ x₁} {inj₁ x₂} = X .fam .trans*
    coproducts .coprod X Y .fam .trans* {inj₂ y} {inj₂ y₁} {inj₂ y₂} = Y .fam .trans*
    coproducts .in₁ .idxf = prop-setoid.inject₁
    coproducts .in₁ .famf .transf x = id _
    coproducts .in₁ .famf .natural e = isEquiv .trans id-left (≈-sym id-right)
    coproducts .in₂ .idxf = prop-setoid.inject₂
    coproducts .in₂ .famf .transf x = id _
    coproducts .in₂ .famf .natural e = isEquiv .trans id-left (≈-sym id-right)
    coproducts .copair f g .idxf = prop-setoid.copair (f .idxf) (g .idxf)
    coproducts .copair f g .famf .transf (inj₁ x) = f .famf .transf x
    coproducts .copair f g .famf .transf (inj₂ y) = g .famf .transf y
    coproducts .copair f g .famf .natural {inj₁ x} {inj₁ x₁} = f .famf .natural
    coproducts .copair f g .famf .natural {inj₂ y} {inj₂ y₁} = g .famf .natural
    coproducts .copair-cong f₁≈f₂ g₁≈g₂ .idxf-eq = prop-setoid.copair-cong (f₁≈f₂ .idxf-eq) (g₁≈g₂ .idxf-eq)
    coproducts .copair-cong f₁≈f₂ g₁≈g₂ .famf-eq .transf-eq {inj₁ x} = f₁≈f₂ .famf-eq .transf-eq
    coproducts .copair-cong f₁≈f₂ g₁≈g₂ .famf-eq .transf-eq {inj₂ y} = g₁≈g₂ .famf-eq .transf-eq
    coproducts .copair-in₁ f g .idxf-eq = prop-setoid.copair-in₁ (f .idxf) (g .idxf)
    coproducts .copair-in₁ {X} {Y} {Z} f g .famf-eq .transf-eq {x} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (f .famf .transf x ∘ id _))
      ≈⟨ ∘-cong₂ id-left ⟩
        Z .fam .subst _ ∘ (f .famf .transf x ∘ id _)
      ≈⟨ ∘-cong (Z .fam .refl*) id-right ⟩
        id _ ∘ f .famf .transf x
      ≈⟨ id-left ⟩
        f .famf .transf x
      ∎ where open ≈-Reasoning isEquiv
    coproducts .copair-in₂ f g .idxf-eq = prop-setoid.copair-in₂ (f .idxf) (g .idxf)
    coproducts .copair-in₂ {X} {Y} {Z} f g .famf-eq .transf-eq {x} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (g .famf .transf x ∘ id _))
      ≈⟨ ∘-cong₂ id-left ⟩
        Z .fam .subst _ ∘ (g .famf .transf x ∘ id _)
      ≈⟨ ∘-cong (Z .fam .refl*) id-right ⟩
        id _ ∘ g .famf .transf x
      ≈⟨ id-left ⟩
        g .famf .transf x
      ∎ where open ≈-Reasoning isEquiv
    coproducts .copair-ext f .idxf-eq = prop-setoid.copair-ext (f .idxf)
    coproducts .copair-ext {X} {Y} {Z} f .famf-eq .transf-eq {inj₁ x} =
      isEquiv .trans (∘-cong (Z .fam .refl*) id-left) (isEquiv .trans id-left id-right)
    coproducts .copair-ext {X} {Y} {Z} f .famf-eq .transf-eq {inj₂ y} =
      isEquiv .trans (∘-cong (Z .fam .refl*) id-left) (isEquiv .trans id-left id-right)

  -- Fam(𝒞) is discretely cocomplete
  module _ where

    open import functor using (Functor; Colimit; HasColimits; IsColimit; NatTrans; ≃-NatTrans)
    open Category 𝒞
    open Functor
    open NatTrans
    open ≃-NatTrans
    open Colimit
    open IsColimit
    open Setoid
    open _⇒s_
    open _⇒f_
    open _≈s_
    open _≃f_
    open Mor

    bigCoproducts : ∀ (S : Setoid os es) → HasColimits (setoid→category S) cat
    bigCoproducts S D .apex .idx .Setoid.Carrier = Σ[ s ∈ S .Carrier ] D .fobj s .idx .Setoid.Carrier
    bigCoproducts S D .apex .idx ._≈_ (s₁ , x₁) (s₂ , x₂) =
      ∃ₚ (S ._≈_ s₁ s₂) λ s₁≈s₂ → D .fobj s₂ .idx ._≈_ (D .fmor ⟪ s₁≈s₂ ⟫ .idxf .func x₁) x₂
    bigCoproducts S D .apex .idx .isEquivalence .refl {s , x} =
      S .refl ,
      D .fmor-id .idxf-eq .func-eq (D .fobj s .idx .refl)
    bigCoproducts S D .apex .idx .isEquivalence .sym {s₁ , x₁} {s₂ , x₂} (s₁≈s₂ , x₁≈x₂) =
      S .sym s₁≈s₂ ,
      (begin
        D .fmor ⟪ _ ⟫ .idxf .func x₂
      ≈⟨ D .fmor ⟪ S .sym s₁≈s₂ ⟫ .idxf .func-resp-≈ (D .fobj s₂ .idx .sym x₁≈x₂) ⟩
        D .fmor ⟪ _ ⟫ .idxf .func (D .fmor ⟪ _ ⟫ .idxf .func x₁)
      ≈˘⟨ D .fmor-comp _ _ .idxf-eq .func-eq (D .fobj s₁ .idx .refl) ⟩
        D .fmor ⟪ _ ⟫ .idxf .func x₁
      ≈⟨ D .fmor-id .idxf-eq .func-eq (D .fobj s₁ .idx .refl) ⟩
        x₁
      ∎)
      where open ≈-Reasoning (D .fobj s₁ .idx .isEquivalence)
    bigCoproducts S D .apex .idx .isEquivalence .trans {s₁ , x₁} {s₂ , x₂} {s₃ , x₃} (s₁≈s₂ , x₁≈x₂) (s₂≈s₃ , x₂≈x₃) =
      S .trans s₁≈s₂ s₂≈s₃ ,
      (begin
        D .fmor ⟪ _ ⟫ .idxf .func x₁
      ≈⟨ D .fmor-comp _ _ .idxf-eq .func-eq (D .fobj s₁ .idx .refl) ⟩
        D .fmor ⟪ _ ⟫ .idxf .func (D .fmor ⟪ _ ⟫ .idxf .func x₁)
      ≈⟨ D .fmor ⟪ _ ⟫ .idxf .func-resp-≈ x₁≈x₂ ⟩
        D .fmor ⟪ _ ⟫ .idxf .func x₂
      ≈⟨ x₂≈x₃ ⟩
        x₃
      ∎)
      where open ≈-Reasoning (D .fobj s₃ .idx .isEquivalence)
    bigCoproducts S D .apex .fam .fm (s , x) = D .fobj s .fam .fm x
    bigCoproducts S D .apex .fam .subst {s₁ , x₁} {s₂ , x₂} (s₁≈s₂ , x₁≈x₂) =
      D .fobj s₂ .fam .subst x₁≈x₂ ∘ D .fmor ⟪ s₁≈s₂ ⟫ .famf .transf x₁
    bigCoproducts S D .apex .fam .refl* {s , x} = D .fmor-id {s} .famf-eq .transf-eq {x}
    bigCoproducts S D .apex .fam .trans* {s₁ , x₁} {s₂ , x₂} {s₃ , x₃} (s₂≈s₃ , x₂≈x₃) (s₁≈s₂ , x₁≈x₂) =
      begin
        D .fobj s₃ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁
      ≈⟨ ∘-cong₁ (D .fobj s₃ .fam .trans* x₂≈x₃ (D .fobj s₃ .idx .trans (D .fmor-comp _ _ .idxf-eq .func-eq (D .fobj s₁ .idx .refl)) (D .fmor ⟪ s₂≈s₃ ⟫ .idxf .func-resp-≈ x₁≈x₂))) ⟩
        (D .fobj s₃ .fam .subst _ ∘ D .fobj s₃ .fam .subst _) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁
      ≈⟨ assoc _ _ _  ⟩
        D .fobj s₃ .fam .subst _ ∘ (D .fobj s₃ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ≈⟨ ∘-cong₂ (∘-cong₁ (D .fobj s₃ .fam .trans* _ _)) ⟩
        D .fobj s₃ .fam .subst _ ∘ ((D .fobj s₃ .fam .subst _ ∘ D .fobj s₃ .fam .subst _) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ≈⟨ ∘-cong₂ (assoc _ _ _) ⟩
        D .fobj s₃ .fam .subst _ ∘ (D .fobj s₃ .fam .subst _ ∘ (D .fobj s₃ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁))
      ≈⟨ ∘-cong₂ (∘-cong₂ (D .fmor-comp ⟪ s₂≈s₃ ⟫ ⟪ s₁≈s₂ ⟫ .famf-eq .transf-eq {x₁})) ⟩
        D .fobj s₃ .fam .subst _ ∘ (D .fobj s₃ .fam .subst _ ∘ (id _ ∘ (D .fmor ⟪ _ ⟫ .famf .transf (D .fmor ⟪ _ ⟫ .idxf .func x₁) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)))
      ≈⟨ ∘-cong₂ (∘-cong₂ id-left) ⟩
        D .fobj s₃ .fam .subst _ ∘ (D .fobj s₃ .fam .subst _ ∘ (D .fmor ⟪ _ ⟫ .famf .transf (D .fmor ⟪ _ ⟫ .idxf .func x₁) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁))
      ≈˘⟨ ∘-cong₂ (assoc _ _ _) ⟩
        D .fobj s₃ .fam .subst _ ∘ ((D .fobj s₃ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf (D .fmor ⟪ _ ⟫ .idxf .func x₁)) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ≈˘⟨ ∘-cong₂ (∘-cong₁ (D .fmor ⟪ s₂≈s₃ ⟫ .famf .natural x₁≈x₂)) ⟩
        D .fobj s₃ .fam .subst _ ∘ ((D .fmor ⟪ _ ⟫ .famf .transf x₂ ∘ D .fobj s₂ .fam .subst _) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ≈⟨ ∘-cong₂ (assoc _ _ _) ⟩
        D .fobj s₃ .fam .subst _ ∘ (D .fmor ⟪ _ ⟫ .famf .transf x₂ ∘ (D .fobj s₂ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁))
      ≈˘⟨ assoc _ _ _ ⟩
        (D .fobj s₃ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₂) ∘ (D .fobj s₂ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ∎
      where open ≈-Reasoning isEquiv
    bigCoproducts S D .cocone .transf s .idxf .func x = s , x
    bigCoproducts S D .cocone .transf s .idxf .func-resp-≈ x₁≈x₂ =
      S .refl , D .fmor-id .idxf-eq .func-eq x₁≈x₂
    bigCoproducts S D .cocone .transf s .famf .transf x = id _
    bigCoproducts S D .cocone .transf s .famf .natural {x₁} {x₂} x₁≈x₂ = begin
        id _ ∘ D .fobj s .fam .subst x₁≈x₂
      ≈˘⟨ ∘-cong₁ (D .fmor-id {s} .famf-eq .transf-eq {x₂}) ⟩
        (D .fobj s .fam. subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₂) ∘ D .fobj s .fam .subst x₁≈x₂
      ≈⟨ assoc _ _ _ ⟩
        D .fobj s .fam. subst _ ∘ (D .fmor ⟪ _ ⟫ .famf .transf x₂ ∘ D .fobj s .fam .subst x₁≈x₂)
      ≈⟨ ∘-cong₂ (D .fmor ⟪ S .refl ⟫ .famf .natural x₁≈x₂) ⟩
        D .fobj s .fam .subst _ ∘ (D .fobj s .fam .subst _ ∘ D .fmor ⟪ S .refl ⟫ .famf .transf x₁)
      ≈˘⟨ assoc _ _ _ ⟩
        (D .fobj s .fam .subst _ ∘ D .fobj s .fam .subst _) ∘ D .fmor ⟪ S .refl ⟫ .famf .transf x₁
      ≈˘⟨ ∘-cong₁ (D .fobj s .fam .trans* _ _) ⟩
        D .fobj s .fam .subst (D .fmor-id .idxf-eq .func-eq x₁≈x₂) ∘ D .fmor ⟪ S .refl ⟫ .famf .transf x₁
      ≈˘⟨ id-right ⟩
        (D .fobj s .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁) ∘ id _
      ∎
      where open ≈-Reasoning isEquiv
    bigCoproducts S D .cocone .natural ⟪ s₁≈s₂ ⟫ .idxf-eq .func-eq x₁≈x₂ =
      s₁≈s₂ , D .fmor ⟪ s₁≈s₂ ⟫ .idxf .func-resp-≈ x₁≈x₂
    bigCoproducts S D .cocone .natural {s₁} {s₂} ⟪ s₁≈s₂ ⟫ .famf-eq .transf-eq {x} = begin
        (D .fobj s₂ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x) ∘ (id _ ∘ (id _ ∘ id _))
      ≈⟨ ∘-cong (∘-cong₁ (D .fobj s₂ .fam .refl*)) id-left ⟩
        (id _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x) ∘ (id _ ∘ id _)
      ≈⟨ ∘-cong (∘-cong₂ (≈-sym id-left)) id-left ⟩
        (id _ ∘ (id _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x)) ∘ id _
      ≈⟨ id-right ⟩
        id _ ∘ (id _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x)
      ∎
      where open ≈-Reasoning isEquiv
    bigCoproducts S D .isColimit .colambda X α .idxf .func (s , x) = α .transf s .idxf .func x
    bigCoproducts S D .isColimit .colambda X α .idxf .func-resp-≈ {s₁ , x₁} {s₂ , x₂} (s₁≈s₂ , x₁≈x₂) =
      X .idx .trans (α .natural ⟪ s₁≈s₂ ⟫ .idxf-eq .func-eq (D .fobj s₁ .idx .refl))
                    (α .transf s₂ .idxf .func-resp-≈ x₁≈x₂)
    bigCoproducts S D .isColimit .colambda X α .famf .transf (s , x) = α .transf s .famf .transf x
    bigCoproducts S D .isColimit .colambda X α .famf .natural {s₁ , x₁} {s₂ , x₂} (s₁≈s₂ , x₁≈x₂) =
      begin
        α .transf s₂ .famf .transf x₂ ∘ (D .fobj s₂ .fam .subst _ ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ≈˘⟨ assoc _ _ _ ⟩
        (α .transf s₂ .famf .transf x₂ ∘ D .fobj s₂ .fam .subst _) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁
      ≈⟨ ∘-cong₁ (α .transf s₂ .famf .natural x₁≈x₂) ⟩
        (X .fam .subst _ ∘ α .transf s₂ .famf .transf (D .fmor ⟪ _ ⟫ .idxf .func x₁)) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁
      ≈⟨ assoc _ _ _ ⟩
        X .fam .subst _ ∘ (α .transf s₂ .famf .transf (D .fmor ⟪ _ ⟫ .idxf .func x₁) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁)
      ≈˘⟨ ∘-cong₂ id-left ⟩
        X .fam .subst _ ∘ (id _ ∘ (α .transf s₂ .famf .transf (D .fmor ⟪ _ ⟫ .idxf .func x₁) ∘ D .fmor ⟪ _ ⟫ .famf .transf x₁))
      ≈˘⟨ ∘-cong₂ (α .natural ⟪ s₁≈s₂ ⟫ .famf-eq .transf-eq {x₁}) ⟩
        X .fam .subst _ ∘ (X .fam .subst _ ∘ (id _ ∘ (id _ ∘ α .transf s₁ .famf .transf x₁)))
      ≈˘⟨ assoc _ _ _ ⟩
        (X .fam .subst _ ∘ X .fam .subst _) ∘ (id _ ∘ (id _ ∘ α .transf s₁ .famf .transf x₁))
      ≈⟨ ∘-cong₂ id-left ⟩
        (X .fam .subst _ ∘ X .fam .subst _) ∘ (id _ ∘ α .transf s₁ .famf .transf x₁)
      ≈⟨ ∘-cong (≈-sym (X .fam .trans* _ _)) id-left ⟩
        X .fam .subst _ ∘ α .transf s₁ .famf .transf x₁
      ∎
      where open ≈-Reasoning isEquiv
    bigCoproducts S D .isColimit .colambda-cong {X} {α} {β} α≃β .idxf-eq .func-eq {s₁ , x₁} {s₂ , x₂} (s₁≈s₂ , x₁≈x₂) =
      begin
        α .transf s₁ .idxf .func x₁
      ≈⟨ α .natural ⟪ s₁≈s₂ ⟫ .idxf-eq .func-eq (D .fobj s₁ .idx .refl) ⟩
        α .transf s₂ .idxf .func (D .fmor ⟪ _ ⟫ .idxf .func x₁)
      ≈⟨ α≃β .transf-eq s₂ .idxf-eq .func-eq (D .fobj s₂ .idx .refl) ⟩
        β .transf s₂ .idxf .func (D .fmor ⟪ _ ⟫ .idxf .func x₁)
      ≈⟨ β .transf s₂ .idxf .func-resp-≈ x₁≈x₂ ⟩
        β .transf s₂ .idxf .func x₂
      ∎
      where open ≈-Reasoning (X .idx .isEquivalence)
    bigCoproducts S D .isColimit .colambda-cong {X} {α} {β} α≃β .famf-eq .transf-eq {s , x} =
      α≃β .transf-eq s .famf-eq .transf-eq {x}
    bigCoproducts S D .isColimit .colambda-coeval X α .transf-eq s .idxf-eq .func-eq = α .transf s .idxf .func-resp-≈
    bigCoproducts S D .isColimit .colambda-coeval X α .transf-eq s .famf-eq .transf-eq {x} = begin
        X .fam .subst _ ∘ (id _ ∘ (α .transf s .famf .transf x ∘ id _))
      ≈⟨ ∘-cong (X .fam .refl*) (∘-cong₂ id-right) ⟩
        id _ ∘ (id _ ∘ α .transf s .famf .transf x)
      ≈⟨ id-left ⟩
        id _ ∘ α .transf s .famf .transf x
      ≈⟨ id-left ⟩
        α .transf s .famf .transf x
      ∎
      where open ≈-Reasoning isEquiv
    bigCoproducts S D .isColimit .colambda-ext X f .idxf-eq .func-eq = f .idxf .func-resp-≈
    bigCoproducts S D .isColimit .colambda-ext X f .famf-eq .transf-eq {s , x} = begin
        X .fam .subst _ ∘ (id _ ∘ (f .famf .transf (s , x) ∘ id _))
      ≈⟨ ∘-cong (X .fam .refl*) (∘-cong₂ id-right) ⟩
        id _ ∘ (id _ ∘ f .famf .transf (s , x))
      ≈⟨ id-left ⟩
        id _ ∘ f .famf .transf (s , x)
      ≈⟨ id-left ⟩
        f .famf .transf (s , x)
      ∎
      where open ≈-Reasoning isEquiv

  -- If 𝒞 has products, then so does the category of families. FIXME:
  -- redo the core of this to just get monoidal products from monoidal
  -- products. Even better, if we have monoidal products in each fibre
  -- and reindexing preserves them, then we get monoidal products in
  -- the total category.
  --
  -- FIXME: could this be generalised to all limits?
  module products (P : HasProducts 𝒞) where

    open Category 𝒞
    open HasProducts
    open IsEquivalence
    open _⇒f_

    _⊗_ : Obj → Obj → Obj
    (X ⊗ Y) .idx = ⊗-setoid (X .idx) (Y .idx)
    (X ⊗ Y) .fam .fm (x , y) = P .prod (X .fam .fm x) (Y .fam .fm y)
    (X ⊗ Y) .fam .subst (e₁ , e₂) =
      prod-m P (X .fam .subst e₁) (Y .fam .subst e₂)
    (X ⊗ Y) .fam .refl* =
      begin
        prod-m P (X .fam .subst _) (Y .fam .subst _)
      ≈⟨ prod-m-cong P (X .fam .refl*) (Y .fam .refl*) ⟩
        prod-m P (id _) (id _)
      ≈⟨ prod-m-id P ⟩
        id _
      ∎ where open ≈-Reasoning isEquiv
    (X ⊗ Y) .fam .trans* {x₁ , y₁} {x₂ , y₂} {x₃ , y₃} (x₂≈x₃ , y₂≈y₃) (x₁≈x₂ , y₁≈y₂) =
      begin
        prod-m P (X .fam .subst _) (Y .fam .subst _)
      ≈⟨ prod-m-cong P (X .fam .trans* _ _) (Y .fam .trans* _ _) ⟩
        prod-m P (X .fam .subst _ ∘ X .fam .subst _) (Y .fam .subst _ ∘ Y .fam .subst _)
      ≈⟨ prod-m-comp P _ _ _ _ ⟩
        prod-m P (X .fam .subst _) (Y .fam .subst _) ∘ prod-m P (X .fam .subst _) (Y .fam .subst _)
      ∎ where open ≈-Reasoning isEquiv

    products : HasProducts cat
    products .prod = _⊗_
    products .p₁ .idxf = prop-setoid.project₁
    products .p₁ .famf .transf (x , y) = P .p₁
    products .p₁ {X} {Y} .famf .natural (e₁ , e₂) =
      begin
        P .p₁ ∘ P .pair (X .fam .subst _ ∘ P .p₁) (Y .fam .subst _ ∘ P .p₂)
      ≈⟨ P .pair-p₁ _ _ ⟩
        X .fam .subst _ ∘ P .p₁
      ∎ where open ≈-Reasoning isEquiv
    products .p₂ .idxf = prop-setoid.project₂
    products .p₂ .famf .transf (x , y) = P .p₂
    products .p₂ {X} {Y} .famf .natural (e₁ , e₂) =
      begin
        P .p₂ ∘ P .pair (X .fam .subst _ ∘ P .p₁) (Y .fam .subst _ ∘ P .p₂)
      ≈⟨ P .pair-p₂ _ _ ⟩
        Y .fam .subst _ ∘ P .p₂
      ∎ where open ≈-Reasoning isEquiv
    products .pair f g .idxf = prop-setoid.pair (f .idxf) (g .idxf)
    products .pair f g .famf .transf x = P .pair (f .famf .transf x) (g .famf .transf x)
    products .pair {X} {Y} {Z} f g .famf .natural {x₁} {x₂} x₁≈x₂ =
      begin
        P .pair (f .famf .transf x₂) (g .famf .transf x₂) ∘ X .fam .subst _
      ≈⟨ pair-natural P _ _ _ ⟩
        P .pair (f .famf .transf x₂ ∘ X .fam .subst _) (g .famf .transf x₂ ∘ X .fam .subst _)
      ≈⟨ P .pair-cong (f .famf .natural x₁≈x₂) (g .famf .natural x₁≈x₂) ⟩
        P .pair (Y .fam .subst _ ∘ f .famf .transf x₁) (Z .fam .subst _ ∘ g .famf .transf x₁)
      ≈⟨ ≈-sym (P .pair-cong (∘-cong₂ (P .pair-p₁ _ _)) (∘-cong₂ (P .pair-p₂ _ _))) ⟩
        P .pair (Y .fam .subst _ ∘ (P .p₁ ∘ P .pair (f .famf .transf x₁) (g .famf .transf x₁))) (Z .fam .subst _ ∘ (P .p₂ ∘ P .pair (f .famf .transf x₁) (g .famf .transf x₁)))
      ≈⟨ ≈-sym (P .pair-cong (assoc _ _ _) (assoc _ _ _)) ⟩
        P .pair ((Y .fam .subst _ ∘ P .p₁) ∘ P .pair (f .famf .transf x₁) (g .famf .transf x₁)) ((Z .fam .subst _ ∘ P .p₂) ∘ P .pair (f .famf .transf x₁) (g .famf .transf x₁))
      ≈⟨ ≈-sym (pair-natural P _ _ _) ⟩
        P .pair (Y .fam .subst _ ∘ P .p₁) (Z .fam .subst _ ∘ P .p₂) ∘ P .pair (f .famf .transf x₁) (g .famf .transf x₁)
      ∎ where open ≈-Reasoning isEquiv
    products .pair-cong f₁≈f₂ g₁≈g₂ .idxf-eq = prop-setoid.pair-cong (f₁≈f₂ .idxf-eq) (g₁≈g₂ .idxf-eq)
    products .pair-cong {X}{Y}{Z} {f₁}{f₂}{g₁}{g₂} f₁≈f₂ g₁≈g₂ .famf-eq ._≃f_.transf-eq {x} =
      begin
        P .pair (Y .fam .subst _ ∘ P .p₁) (Z .fam .subst _ ∘ P .p₂) ∘ P .pair (f₁ .famf .transf x) (g₁ .famf .transf x)
      ≈⟨ pair-compose P _ _ _ _ ⟩
        P .pair (Y .fam .subst _ ∘ f₁ .famf .transf x) (Z .fam .subst _ ∘ g₁ .famf .transf x)
      ≈⟨ P .pair-cong (f₁≈f₂ .famf-eq ._≃f_.transf-eq) (g₁≈g₂ .famf-eq ._≃f_.transf-eq) ⟩
        P .pair (f₂ .famf .transf x) (g₂ .famf .transf x)
      ∎ where open ≈-Reasoning isEquiv
    products .pair-p₁ {X} {Y} {Z} f g .idxf-eq = Setoid-products _ _ .pair-p₁ _ _
    products .pair-p₁ {X} {Y} {Z} f g .famf-eq ._≃f_.transf-eq {x} =
      begin
        Y .fam .subst _ ∘ (id _ ∘ (P .p₁ ∘ P .pair (f .famf .transf x) (g .famf .transf x)))
      ≈⟨ ∘-cong₂ id-left ⟩
        Y .fam .subst _ ∘ (P .p₁ ∘ P .pair (f .famf .transf x) (g .famf .transf x))
      ≈⟨ ∘-cong (Y .fam .refl*) (P .pair-p₁ _ _) ⟩
        id _ ∘ f .famf .transf x
      ≈⟨ id-left ⟩
        f .famf .transf x
      ∎ where open ≈-Reasoning isEquiv
    products .pair-p₂ {X} {Y} {Z} f g .idxf-eq = Setoid-products _ _ .pair-p₂ _ _
    products .pair-p₂ {X} {Y} {Z} f g .famf-eq ._≃f_.transf-eq {x} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (P .p₂ ∘ P .pair (f .famf .transf x) (g .famf .transf x)))
      ≈⟨ ∘-cong₂ id-left ⟩
        Z .fam .subst _ ∘ (P .p₂ ∘ P .pair (f .famf .transf x) (g .famf .transf x))
      ≈⟨ ∘-cong (Z .fam .refl*) (P .pair-p₂ _ _) ⟩
        id _ ∘ g .famf .transf x
      ≈⟨ id-left ⟩
        g .famf .transf x
      ∎ where open ≈-Reasoning isEquiv
    products .pair-ext f .idxf-eq = Setoid-products _ _ .pair-ext _
    products .pair-ext {X}{Y}{Z} f .famf-eq ._≃f_.transf-eq {x} =
      begin
        P .pair (Y .fam .subst _ ∘ P .p₁) (Z .fam .subst _ ∘ P .p₂) ∘ P .pair (id _ ∘ (P .p₁ ∘ f .famf .transf x)) (id _ ∘ (P .p₂ ∘ f .famf .transf x))
      ≈⟨ ∘-cong₂ (pair-cong P id-left id-left) ⟩
        P .pair (Y .fam .subst _ ∘ P .p₁) (Z .fam .subst _ ∘ P .p₂) ∘ P .pair (P .p₁ ∘ f .famf .transf x) (P .p₂ ∘ f .famf .transf x)
      ≈⟨ pair-compose P _ _ _ _ ⟩
        P .pair (Y .fam .subst _ ∘ (P .p₁ ∘ f .famf .transf x)) (Z .fam .subst _ ∘ (P .p₂ ∘ f .famf .transf x))
      ≈⟨ P .pair-cong (∘-cong₁ (Y .fam .refl*)) (∘-cong₁ (Z .fam .refl*)) ⟩
        P .pair (id _ ∘ (P .p₁ ∘ f .famf .transf x)) (id _ ∘ (P .p₂ ∘ f .famf .transf x))
      ≈⟨ P .pair-cong id-left id-left ⟩
        P .pair (P .p₁ ∘ f .famf .transf x) (P .p₂ ∘ f .famf .transf x)
      ≈⟨ P .pair-ext _ ⟩
        f .famf .transf x
      ∎ where open ≈-Reasoning isEquiv

    simple-monoidal : ∀ {X Y x y} → Mor (simple[ X , x ] ⊗ simple[ Y , y ]) simple[ ⊗-setoid X Y , P .prod x y ]
    simple-monoidal .idxf = idS _
    simple-monoidal .famf .transf _ = id _
    simple-monoidal .famf .natural (_ , _) = ∘-cong₂ (prod-m-id P)

    open HasStrongCoproducts

    strongCoproducts : HasStrongCoproducts cat products
    strongCoproducts .coprod = coproducts .HasCoproducts.coprod
    strongCoproducts .in₁ = coproducts .HasCoproducts.in₁
    strongCoproducts .in₂ = coproducts .HasCoproducts.in₂
    strongCoproducts .copair f g .idxf = prop-setoid.case (f .idxf) (g .idxf)
    strongCoproducts .copair f g .famf .transf (w , inj₁ x) = f .famf .transf (w , x)
    strongCoproducts .copair f g .famf .transf (w , inj₂ y) = g .famf .transf (w , y)
    strongCoproducts .copair {W}{X}{Y}{Z} f g .famf .natural {w₁ , inj₁ x₁} {w₂ , inj₁ x₂} (w₁≈w₂ , e) =
      f .famf .natural (w₁≈w₂ , e)
    strongCoproducts .copair f g .famf .natural {w₁ , inj₂ y} {w₂ , inj₂ y₁} (w₁≈w₂ , e) =
      g .famf .natural (w₁≈w₂ , e)
    strongCoproducts .copair-cong f₁≈f₂ g₁≈g₂ .idxf-eq ._≈s_.func-eq {w₁ , inj₁ x₁} {w₂ , inj₁ x₂} (w₁≈w₂ , x₁≈x₂) =
      f₁≈f₂ .idxf-eq ._≈s_.func-eq (w₁≈w₂ , x₁≈x₂)
    strongCoproducts .copair-cong f₁≈f₂ g₁≈g₂ .idxf-eq ._≈s_.func-eq {w₁ , inj₂ y₁} {w₂ , inj₂ y₂} (w₁≈w₂ , y₁≈y₂) =
      g₁≈g₂ .idxf-eq ._≈s_.func-eq (w₁≈w₂ , y₁≈y₂)
    strongCoproducts .copair-cong f₁≈f₂ g₁≈g₂ .famf-eq ._≃f_.transf-eq {w , inj₁ x} =
      f₁≈f₂ .famf-eq ._≃f_.transf-eq
    strongCoproducts .copair-cong f₁≈f₂ g₁≈g₂ .famf-eq ._≃f_.transf-eq {w , inj₂ y} =
      g₁≈g₂ .famf-eq ._≃f_.transf-eq
    strongCoproducts .copair-in₁ f g .idxf-eq ._≈s_.func-eq (w₁≈w₂ , x₁≈x₂) =
      f .idxf ._⇒s_.func-resp-≈ (w₁≈w₂ , x₁≈x₂)
    strongCoproducts .copair-in₁ {W} {X} {Y} {Z} f g .famf-eq ._≃f_.transf-eq {w , x} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (f .famf .transf (w , x) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂))))
      ≈⟨ ∘-cong ≈-refl id-left ⟩
        Z .fam .subst _ ∘ (f .famf .transf (w , x) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂)))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong ≈-refl (≈-trans id-left id-left))) ⟩
        Z .fam .subst _ ∘ (f .famf .transf (w , x) ∘ P .pair (P .p₁) (P .p₂))
      ≈˘⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong id-right id-right)) ⟩
        Z .fam .subst _ ∘ (f .famf .transf (w , x) ∘ P .pair (P .p₁ ∘ id _) (P .p₂ ∘ id _))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-ext (id _))) ⟩
        Z .fam .subst _ ∘ (f .famf .transf (w , x) ∘ id _)
      ≈⟨ ∘-cong (Z .fam .refl*) id-right ⟩
        id _ ∘ f .famf .transf (w , x)
      ≈⟨ id-left ⟩
        f .famf .transf (w , x)
      ∎ where open ≈-Reasoning isEquiv
    strongCoproducts .copair-in₂ f g .idxf-eq ._≈s_.func-eq (w₁≈w₂ , y₁≈y₂) =
      g .idxf ._⇒s_.func-resp-≈ (w₁≈w₂ , y₁≈y₂)
    strongCoproducts .copair-in₂ {W} {X} {Y} {Z} f g .famf-eq ._≃f_.transf-eq {w , y} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (g .famf .transf (w , y) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂))))
      ≈⟨ ∘-cong ≈-refl id-left ⟩
        Z .fam .subst _ ∘ (g .famf .transf (w , y) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂)))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong ≈-refl (≈-trans id-left id-left))) ⟩
        Z .fam .subst _ ∘ (g .famf .transf (w , y) ∘ P .pair (P .p₁) (P .p₂))
      ≈˘⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong id-right id-right)) ⟩
        Z .fam .subst _ ∘ (g .famf .transf (w , y) ∘ P .pair (P .p₁ ∘ id _) (P .p₂ ∘ id _))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-ext (id _))) ⟩
        Z .fam .subst _ ∘ (g .famf .transf (w , y) ∘ id _)
      ≈⟨ ∘-cong (Z .fam .refl*) id-right ⟩
        id _ ∘ g .famf .transf (w , y)
      ≈⟨ id-left ⟩
        g .famf .transf (w , y)
      ∎ where open ≈-Reasoning isEquiv
    strongCoproducts .copair-ext h .idxf-eq ._≈s_.func-eq {w₁ , inj₁ x₁} {w₂ , inj₁ x₂} (w₁≈w₂ , x₁≈x₂) =
      h .idxf ._⇒s_.func-resp-≈ (w₁≈w₂ , x₁≈x₂)
    strongCoproducts .copair-ext h .idxf-eq ._≈s_.func-eq {w₁ , inj₂ y₁} {w₂ , inj₂ y₂} (w₁≈w₂ , y₁≈y₂) =
      h .idxf ._⇒s_.func-resp-≈ (w₁≈w₂ , y₁≈y₂)
    strongCoproducts .copair-ext {W} {X} {Y} {Z} h .famf-eq ._≃f_.transf-eq {w , inj₁ x} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (h .famf .transf (w , inj₁ x) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂))))
      ≈⟨ ∘-cong ≈-refl id-left ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₁ x) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂)))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong ≈-refl (≈-trans id-left id-left))) ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₁ x) ∘ P .pair (P .p₁) (P .p₂))
      ≈˘⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong id-right id-right)) ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₁ x) ∘ P .pair (P .p₁ ∘ id _) (P .p₂ ∘ id _))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-ext (id _))) ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₁ x) ∘ id _)
      ≈⟨ ∘-cong (Z .fam .refl*) id-right ⟩
        id _ ∘ h .famf .transf (w , inj₁ x)
      ≈⟨ id-left ⟩
        h .famf .transf (w , inj₁ x)
      ∎ where open ≈-Reasoning isEquiv
    strongCoproducts .copair-ext {W} {X} {Y} {Z} h .famf-eq ._≃f_.transf-eq {w , inj₂ y} =
      begin
        Z .fam .subst _ ∘ (id _ ∘ (h .famf .transf (w , inj₂ y) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂))))
      ≈⟨ ∘-cong ≈-refl id-left ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₂ y) ∘ P .pair (P .p₁) (id _ ∘ (id _ ∘ P .p₂)))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong ≈-refl (≈-trans id-left id-left))) ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₂ y) ∘ P .pair (P .p₁) (P .p₂))
      ≈˘⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-cong id-right id-right)) ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₂ y) ∘ P .pair (P .p₁ ∘ id _) (P .p₂ ∘ id _))
      ≈⟨ ∘-cong ≈-refl (∘-cong ≈-refl (P .pair-ext (id _))) ⟩
        Z .fam .subst _ ∘ (h .famf .transf (w , inj₂ y) ∘ id _)
      ≈⟨ ∘-cong (Z .fam .refl*) id-right ⟩
        id _ ∘ h .famf .transf (w , inj₂ y)
      ≈⟨ id-left ⟩
        h .famf .transf (w , inj₂ y)
      ∎ where open ≈-Reasoning isEquiv

-- FIXME: every functor 𝒞 ⇒ 𝒟 gives a functor Fam(𝒞) ⇒ Fam(𝒟), and
-- this carries over to natural transformations. So we have functors:
--    F : Functor [ 𝒞 ⇒ 𝒟 ] [ Fam 𝒞 ⇒ Fam 𝒟 ]
{-
  module monad (Mon : Monad 𝒞) where

    open Category 𝒞
    open IsEquivalence
    open Monad
    open _⇒f_
    open _≃f_

    monad : Monad cat
    monad .M X .idx = X .idx
    monad .M X .fam .fm x = Mon .M (X .fam .fm x)
    monad .M X .fam .subst x≈y = Mon .map (X .fam .subst x≈y)
    monad .M X .fam .refl* =
      begin
        Mon .map (X .fam .subst _)
      ≈⟨ Mon .map-cong (X .fam .refl*) ⟩
        Mon .map (id _)
      ≈⟨ Mon .map-id ⟩
        id _
      ∎ where open ≈-Reasoning isEquiv
    monad .M X .fam .trans* y≈z x≈y =
      begin
        Mon .map (X .fam .subst _)
      ≈⟨ Mon .map-cong (X .fam .trans* _ _) ⟩
        Mon .map (X .fam .subst _ ∘ X .fam .subst _)
      ≈⟨ Mon .map-comp _ _ ⟩
        Mon .map (X .fam .subst _) ∘ Mon .map (X .fam .subst _)
      ∎ where open ≈-Reasoning isEquiv
    monad .map f .idxf = f .idxf
    monad .map f .famf .transf x = Mon .map (f .famf .transf x)
    monad .map {X} {Y} f .famf .natural x₁≈x₂ =
      begin
        Mon .map (f .famf .transf _) ∘ Mon .map (X .fam .subst _)
      ≈⟨ ≈-sym (Mon .map-comp _ _) ⟩
        Mon .map (f .famf .transf _ ∘ X .fam .subst _)
      ≈⟨ Mon .map-cong (f .famf .natural _) ⟩
        Mon .map (Y .fam .subst _ ∘ f .famf .transf _)
      ≈⟨ Mon .map-comp _ _ ⟩
        Mon .map (Y .fam .subst _) ∘ Mon .map (f .famf .transf _)
      ∎ where open ≈-Reasoning isEquiv
    monad .unit .idxf = idS _
    monad .unit .famf .transf x = Mon .unit
    monad .unit .famf .natural e = Mon .unit-natural _
    monad .join .idxf = idS _
    monad .join .famf .transf x = Mon .join
    monad .join .famf .natural e = Mon .join-natural _
    monad .map-cong eq .idxf-eq = eq .idxf-eq
    monad .map-cong eq .famf-eq .transf-eq {x} =
      isEquiv .trans (≈-sym (Mon .map-comp _ _))
                     (Mon .map-cong (eq .famf-eq .transf-eq))
    monad .map-id .idxf-eq = ≈s-isEquivalence .refl
    monad .map-id {X} .famf-eq .transf-eq {x} =
      begin
        Mon .map (X .fam .subst _) ∘ Mon .map (id _)
      ≈⟨ ∘-cong₁ (Mon .map-cong (X .fam .refl*)) ⟩
        Mon .map (id _) ∘ Mon .map (id _)
      ≈⟨ ∘-cong (Mon .map-id) (Mon .map-id) ⟩
        id _ ∘ id _
      ≈⟨ id-left ⟩
        id _
      ∎
      where open ≈-Reasoning isEquiv
    monad .map-comp f g .idxf-eq = ≈s-isEquivalence .refl
    monad .map-comp {X} {Y} {Z} f g .famf-eq .transf-eq {x} =
      begin
        Mon .map (Z .fam .subst _) ∘ Mon .map (f .famf .transf _ ∘ g .famf .transf x)
      ≈⟨ ∘-cong₁ (Mon .map-cong (Z .fam .refl*)) ⟩
        Mon .map (id _) ∘ Mon .map (f .famf .transf _ ∘ g .famf .transf x)
      ≈⟨ ∘-cong (Mon .map-id) (Mon .map-comp _ _) ⟩
        id _ ∘ (Mon .map (f .famf .transf _) ∘ Mon .map (g .famf .transf x))
      ≈⟨ id-left ⟩
        Mon .map (f .famf .transf _) ∘ Mon .map (g .famf .transf x)
      ∎
      where open ≈-Reasoning isEquiv
    monad .unit-natural f .idxf-eq =
      ≈s-isEquivalence .trans prop-setoid.id-left (≈s-isEquivalence .sym prop-setoid.id-right)
    monad .unit-natural {X}{Y} f .famf-eq .transf-eq {x} =
      begin
        Mon .map (Y .fam .subst _) ∘ (Mon .unit ∘ f .famf .transf x)
      ≈⟨ ∘-cong (Mon .map-cong (Y .fam .refl*)) (Mon .unit-natural (f .famf .transf x)) ⟩
        Mon .map (id _) ∘ (Mon .map (f .famf .transf x) ∘ Mon .unit)
      ≈⟨ ∘-cong₁ (Mon .map-id) ⟩
        id _ ∘ (Mon .map (f .famf .transf x) ∘ Mon .unit)
      ≈⟨ id-left ⟩
        Mon .map (f .famf .transf x) ∘ Mon .unit
      ∎
      where open ≈-Reasoning isEquiv
    monad .join-natural f .idxf-eq =
      ≈s-isEquivalence .trans prop-setoid.id-left (≈s-isEquivalence .sym prop-setoid.id-right)
    monad .join-natural {X} {Y} f .famf-eq .transf-eq {x} =
      begin
        Mon .map (Y .fam .subst _) ∘ (Mon .join ∘ Mon .map (Mon .map (f .famf .transf x)))
      ≈⟨ ∘-cong (Mon .map-cong (Y .fam .refl*)) (Mon .join-natural _) ⟩
        Mon .map (id _) ∘ (Mon .map (f .famf .transf x) ∘ Mon .join)
      ≈⟨ ∘-cong₁ (Mon .map-id) ⟩
        id _ ∘ (Mon .map (f .famf .transf x) ∘ Mon .join)
      ≈⟨ id-left ⟩
        Mon .map (f .famf .transf x) ∘ Mon .join
      ∎
      where open ≈-Reasoning isEquiv
-}

-- Singleton families: one-point families on objects of 𝒞
module Singletons {o m e} os es {𝒞 : Category o m e} where

  open import functor using (Functor; Colimit)
  import Data.Unit as Unit
  import Data.Product as Prod
  open CategoryOfFamilies os es 𝒞
  open Obj
  open Mor
  open Fam
  open _⇒f_
  open _≃_
  open _≃f_
  open Category cat using (Iso; ≈-refl; _≈_; _∘_)
  open Iso
  open Functor
  open Colimit
  open prop-setoid._⇒_
  open prop-setoid._≃m_

  private
    module 𝒞 = Category 𝒞

  -- Diagram of singletons on fibres of family, indexed by its index set
  singletons : (X : Obj) → Functor (setoid→category (X .idx)) cat
  singletons X .fobj s = simple[ 𝟙 , X .fam .fm s ]
  singletons X .fmor ⟪ p ⟫ = simplef[ idS 𝟙 , X .fam .subst p ]
  singletons X .fmor-cong _ = ≈-refl
  singletons X .fmor-id .idxf-eq = ≈s-isEquivalence .refl
  singletons X .fmor-id .famf-eq .transf-eq = 𝒞.≈-trans 𝒞.id-left (X .fam .refl*)
  singletons X .fmor-comp ⟪ p ⟫ ⟪ q ⟫ .idxf-eq = ≈s-isEquivalence .sym prop-setoid.id-left
  singletons X .fmor-comp ⟪ p ⟫ ⟪ q ⟫ .famf-eq .transf-eq =
    𝒞.≈-trans 𝒞.id-left (𝒞.≈-trans (X .fam .trans* p q) (𝒞.≈-sym 𝒞.id-left))

  -- Family as set-indexed coproduct of singletons on its fibres
  coproduct-of-singletons : (X : Obj) → Iso (bigCoproducts (X .idx) (singletons X) .apex) X
  coproduct-of-singletons X .fwd .idxf .func (s Prod., _) = s
  coproduct-of-singletons X .fwd .idxf .func-resp-≈ (e , _) = e
  coproduct-of-singletons X .fwd .famf .transf _ = 𝒞.id _
  coproduct-of-singletons X .fwd .famf .natural _ =
    𝒞.≈-trans 𝒞.id-left (𝒞.≈-trans 𝒞.id-left (𝒞.≈-sym 𝒞.id-right))
  coproduct-of-singletons X .bwd .idxf .func s = s Prod., lift Unit.tt
  coproduct-of-singletons X .bwd .idxf .func-resp-≈ e = e , _
  coproduct-of-singletons X .bwd .famf .transf _ = 𝒞.id _
  coproduct-of-singletons X .bwd .famf .natural _ =
    𝒞.≈-trans 𝒞.id-left (𝒞.≈-sym (𝒞.≈-trans 𝒞.id-right 𝒞.id-left))
  coproduct-of-singletons X .fwd∘bwd≈id .idxf-eq .func-eq e = e
  coproduct-of-singletons X .fwd∘bwd≈id .famf-eq .transf-eq =
    𝒞.≈-trans (𝒞.∘-cong (X .fam .refl*) (𝒞.≈-trans 𝒞.id-left 𝒞.id-left)) 𝒞.id-left
  coproduct-of-singletons X .bwd∘fwd≈id .idxf-eq .func-eq (e , _) = e , _
  coproduct-of-singletons X .bwd∘fwd≈id .famf-eq .transf-eq =
    𝒞.≈-trans
      (𝒞.∘-cong (𝒞.≈-trans 𝒞.id-left (X .fam .refl*)) (𝒞.≈-trans 𝒞.id-left 𝒞.id-left))
      𝒞.id-left

  -- Singleton on product as product of singletons
  module _ (Prods : HasProducts 𝒞) where
    private
      module ⊗M = products Prods
      module PH = HasProducts Prods
      module FPH = HasProducts ⊗M.products
    open ⊗M using (_⊗_)

    simple-⊗ : ∀ {a b} → Iso simple[ 𝟙 , PH.prod a b ] (simple[ 𝟙 , a ] ⊗ simple[ 𝟙 , b ])
    simple-⊗ .fwd .idxf .func _ = lift Unit.tt Prod., lift Unit.tt
    simple-⊗ .fwd .idxf .func-resp-≈ _ = _
    simple-⊗ .fwd .famf .transf _ = 𝒞.id _
    simple-⊗ .fwd .famf .natural _ =
      𝒞.≈-trans 𝒞.id-left (𝒞.≈-sym (𝒞.≈-trans 𝒞.id-right PH.prod-m-id))
    simple-⊗ .bwd .idxf .func _ = lift Unit.tt
    simple-⊗ .bwd .idxf .func-resp-≈ _ = _
    simple-⊗ .bwd .famf .transf _ = 𝒞.id _
    simple-⊗ .bwd .famf .natural _ =
      𝒞.≈-trans (𝒞.≈-trans 𝒞.id-left PH.prod-m-id) (𝒞.≈-sym 𝒞.id-left)
    simple-⊗ .fwd∘bwd≈id .idxf-eq .func-eq _ = _ , _
    simple-⊗ .fwd∘bwd≈id .famf-eq .transf-eq =
      𝒞.≈-trans (𝒞.∘-cong PH.prod-m-id (𝒞.≈-trans 𝒞.id-left 𝒞.id-left)) 𝒞.id-left
    simple-⊗ .bwd∘fwd≈id .idxf-eq .func-eq _ = _
    simple-⊗ .bwd∘fwd≈id .famf-eq .transf-eq =
      𝒞.≈-trans 𝒞.id-left (𝒞.≈-trans 𝒞.id-left 𝒞.id-left)

    -- Naturality of product comparison in both fibres
    simple-⊗-natural : ∀ {a a' b b'} (f : a 𝒞.⇒ a') (g : b 𝒞.⇒ b') →
      (simple-⊗ .fwd ∘ simplef[ idS 𝟙 , PH.prod-m f g ]) ≈
      (FPH.prod-m simplef[ idS 𝟙 , f ] simplef[ idS 𝟙 , g ] ∘ simple-⊗ .fwd)
    simple-⊗-natural f g .idxf-eq .func-eq _ = _
    simple-⊗-natural f g .famf-eq .transf-eq =
      𝒞.≈-trans (𝒞.∘-cong PH.prod-m-id 𝒞.≈-refl)
        (𝒞.≈-trans 𝒞.id-left
          (𝒞.≈-trans 𝒞.id-left
            (𝒞.≈-trans 𝒞.id-left
              (𝒞.≈-sym (𝒞.≈-trans 𝒞.id-left
                (𝒞.≈-trans 𝒞.id-right (PH.pair-cong 𝒞.id-left 𝒞.id-left)))))))

-- Set-indexed coproducts of families are stable, given index equality at carrier level
module StableCoproducts {o m e os} (𝒞 : Category o m e) where

  open import Data.Product using (Σ; proj₁; proj₂)
  open import prop using (∃ₛ; Prf)
  open prop.∃ₚ using (fst; snd)
  open import functor using (Functor; HasColimits; Colimit; NatTrans; constF)
  import indexed-coproducts

  open CategoryOfFamilies os os 𝒞
  open Obj
  open Mor
  open _≃_
  open import prop-setoid using (_⇒_)
  open _⇒s_
  open _≈s_
  open _⇒f_
  open _≃f_
  open Setoid
  open Category 𝒞 using ()
    renaming (_∘_ to _∘C_; id to idC; _≈_ to _≈C_;
              id-left to id-leftC; id-right to id-rightC;
              ≈-refl to ≈-reflC; ≈-sym to ≈-symC; ≈-trans to ≈-transC;
              assoc to assocC; ∘-cong to ∘-congC; ∘-cong₁ to ∘-cong₁C; ∘-cong₂ to ∘-cong₂C)
  open Category cat using (Iso) renaming (_∘_ to _∘cat_; ≈-trans to ≃-transC; ≈-sym to ≃-symC)
  open Iso
  open Functor

  module SI = indexed-coproducts.stable {𝒞 = cat} bigCoproducts
  open SI using (IdxStable; IdxStableBits; ∐; inj)

  bigCoproducts-stable : IdxStable
  bigCoproducts-stable {S} {D} {x} {y} f g = record { E = E ; leg = leg ; h = h ; eq = eq }
    where
      -- Component and index in coproduct for each index of y
      p : y .idx ⇒ (∐ S D) .idx
      p = Mor-∘ (f .bwd) g .idxf

      sOf : y .idx .Carrier → S .Carrier
      sOf i = proj₁ (p .func i)

      dOf : (i : y .idx .Carrier) → D .fobj (sOf i) .idx .Carrier
      dOf i = proj₂ (p .func i)

      pfam = Mor-∘ (f .bwd) g .famf

      -- Summand of y at s: indices of y mapped into component s
      E : Functor (setoid→category S) cat
      E .fobj s .idx .Carrier = ∃ₛ (y .idx .Carrier) (λ i → S ._≈_ (sOf i) s)
      E .fobj s .idx ._≈_ (i , _) (j , _) = y .idx ._≈_ i j
      E .fobj s .idx .isEquivalence .IsEquivalence.refl = y .idx .isEquivalence .IsEquivalence.refl
      E .fobj s .idx .isEquivalence .IsEquivalence.sym e = y .idx .isEquivalence .IsEquivalence.sym e
      E .fobj s .idx .isEquivalence .IsEquivalence.trans e₁ e₂ = y .idx .isEquivalence .IsEquivalence.trans e₁ e₂
      E .fobj s .fam .indexed-family.Fam.fm (i , _) = y .fam .indexed-family.Fam.fm i
      E .fobj s .fam .indexed-family.Fam.subst {i , _} {j , _} e = y .fam .indexed-family.Fam.subst e
      E .fobj s .fam .indexed-family.Fam.refl* {i , _} = y .fam .indexed-family.Fam.refl*
      E .fobj s .fam .indexed-family.Fam.trans* {i , _} {j , _} {k , _} e₁ e₂ = y .fam .indexed-family.Fam.trans* e₁ e₂
      E .fmor ⟪ s≈s' ⟫ .idxf .func (i , pf) = i , S .trans pf s≈s'
      E .fmor ⟪ s≈s' ⟫ .idxf .func-resp-≈ {i , _} {j , _} i≈j = i≈j
      E .fmor ⟪ s≈s' ⟫ .famf .transf (i , _) = idC (y .fam .indexed-family.Fam.fm i)
      E .fmor ⟪ s≈s' ⟫ .famf .natural {i , _} {j , _} e = ≈-transC id-leftC (≈-symC id-rightC)
      E .fmor-cong _ .idxf-eq .func-eq i≈j = i≈j
      E .fmor-cong _ .famf-eq .transf-eq = ≈-transC id-rightC (y .fam .indexed-family.Fam.refl*)
      E .fmor-id .idxf-eq .func-eq i≈j = i≈j
      E .fmor-id .famf-eq .transf-eq = ≈-transC id-rightC (y .fam .indexed-family.Fam.refl*)
      E .fmor-comp _ _ .idxf-eq .func-eq i≈j = i≈j
      E .fmor-comp _ _ .famf-eq .transf-eq {i , _} = ≈-transC id-rightC (≈-transC (y .fam .indexed-family.Fam.refl*) (≈-symC (≈-transC id-leftC id-leftC)))

      -- Map from summand of y to summand of x at same index
      leg : ∀ s → Mor (E .fobj s) (D .fobj s)
      leg s .idxf .func (i , pf) = D .fmor ⟪ pf ⟫ .idxf .func (dOf i)
      leg s .idxf .func-resp-≈ {i , pf} {j , pf'} i≈j =
        D .fobj s .idx .trans
          (D .fmor-cong {f₁ = ⟪ pf ⟫} {f₂ = ⟪ S .trans (p .func-resp-≈ i≈j .fst) pf' ⟫} tt
             .idxf-eq .func-eq (D .fobj (sOf i) .idx .refl))
          (D .fobj s .idx .trans
            (D .fmor-comp ⟪ pf' ⟫ ⟪ p .func-resp-≈ i≈j .fst ⟫ .idxf-eq .func-eq (D .fobj (sOf i) .idx .refl))
            (D .fmor ⟪ pf' ⟫ .idxf .func-resp-≈ (p .func-resp-≈ i≈j .snd)))
      leg s .famf .transf (i , pf) =
        D .fmor ⟪ pf ⟫ .famf .transf (dOf i) ∘C pfam .transf i
      leg s .famf .natural {i , pf} {j , pf'} i≈j =
        ≈-transC (assocC _ _ _)
          (≈-transC (∘-cong₂C (pfam .natural i≈j))
            (≈-transC (≈-symC (assocC _ _ _))
              (≈-transC (∘-cong₁C core)
                (assocC _ _ _))))
        where
          e₀ : S ._≈_ (sOf i) (sOf j)
          e₀ = p .func-resp-≈ i≈j .fst

          e₁ : D .fobj (sOf j) .idx ._≈_ (D .fmor ⟪ e₀ ⟫ .idxf .func (dOf i)) (dOf j)
          e₁ = p .func-resp-≈ i≈j .snd

          legresp : D .fobj s .idx ._≈_ (D .fmor ⟪ pf ⟫ .idxf .func (dOf i)) (D .fmor ⟪ pf' ⟫ .idxf .func (dOf j))
          legresp = leg s .idxf .func-resp-≈ {i , pf} {j , pf'} i≈j

          -- Transport along composite proof as two-step transport, since proofs are definitionally equal
          q₂ : D .fobj s .idx ._≈_ (D .fmor ⟪ pf' ⟫ .idxf .func (D .fmor ⟪ e₀ ⟫ .idxf .func (dOf i))) (D .fmor ⟪ pf ⟫ .idxf .func (dOf i))
          q₂ = D .fobj s .idx .sym (D .fmor-comp ⟪ pf' ⟫ ⟪ e₀ ⟫ .idxf-eq .func-eq (D .fobj (sOf i) .idx .refl))

          Dcomp : Category._≈_ cat (D .fmor ⟪ pf' ⟫ ∘cat D .fmor ⟪ e₀ ⟫) (D .fmor ⟪ pf ⟫)
          Dcomp = ≃-symC (D .fmor-comp ⟪ pf' ⟫ ⟪ e₀ ⟫)

          core : (D .fmor ⟪ pf' ⟫ .famf .transf (dOf j) ∘C (∐ S D) .fam .indexed-family.Fam.subst (p .func-resp-≈ i≈j))
                 ≈C (D .fobj s .fam .indexed-family.Fam.subst legresp ∘C D .fmor ⟪ pf ⟫ .famf .transf (dOf i))
          core =
            ≈-transC (≈-symC (assocC _ _ _))
              (≈-transC (∘-cong₁C (D .fmor ⟪ pf' ⟫ .famf .natural e₁))
                (≈-transC (assocC _ _ _)
                  (≈-transC (∘-cong₂C (≈-symC id-leftC))
                    (≈-transC (∘-cong₁C (D .fobj s .fam .indexed-family.Fam.trans* legresp q₂))
                      (≈-transC (assocC _ _ _)
                        (∘-cong₂C (Dcomp .famf-eq .transf-eq {dOf i})))))))

      -- Decomposition of y into summands
      fwd-h : Mor (∐ S E) y
      fwd-h .idxf .func (s , i , _) = i
      fwd-h .idxf .func-resp-≈ {s₁ , i , _} {s₂ , j , _} (_ , i≈j) = i≈j
      fwd-h .famf .transf (s , i , _) = idC (y .fam .indexed-family.Fam.fm i)
      fwd-h .famf .natural e = id-leftC

      bwd-h : Mor y (∐ S E)
      bwd-h .idxf .func i = sOf i , i , S .refl
      bwd-h .idxf .func-resp-≈ {i} {j} i≈j = p .func-resp-≈ i≈j .fst , i≈j
      bwd-h .famf .transf i = idC (y .fam .indexed-family.Fam.fm i)
      bwd-h .famf .natural e = ≈-transC id-leftC (≈-symC (≈-transC id-rightC id-rightC))

      h : Iso (∐ S E) y
      h .fwd = fwd-h
      h .bwd = bwd-h
      h .fwd∘bwd≈id .idxf-eq .func-eq i≈j = i≈j
      h .fwd∘bwd≈id .famf-eq .transf-eq = ≈-transC (∘-congC (y .fam .indexed-family.Fam.refl*) (≈-transC (∘-cong₂C id-leftC) id-leftC)) id-leftC
      h .bwd∘fwd≈id .idxf-eq .func-eq {s , i , pf} {s' , j , pf'} (w , i≈j) = S .trans pf w , i≈j
      h .bwd∘fwd≈id .famf-eq .transf-eq = ≈-transC (∘-congC (≈-transC id-rightC (y .fam .indexed-family.Fam.refl*)) (≈-transC id-leftC id-leftC)) id-leftC

      eq : ∀ s → Mor-∘ (f .fwd) (Mor-∘ (inj D s) (leg s)) ≃ Mor-∘ g (Mor-∘ (h .fwd) (inj E s))
      eq s .idxf-eq .func-eq {i , pf} {i' , pf'} i≈i' =
        x .idx .trans (f .fwd .idxf .func-resp-≈ apex-eq)
          (x .idx .trans (f .fwd∘bwd≈id .idxf-eq .func-eq (x .idx .refl))
                         (g .idxf .func-resp-≈ i≈i'))
        where
          apex-eq : (∐ S D) .idx ._≈_ (s , D .fmor ⟪ pf ⟫ .idxf .func (dOf i)) (p .func i)
          apex-eq = S .sym pf ,
            D .fobj (sOf i) .idx .trans
              (D .fobj (sOf i) .idx .sym (D .fmor-comp ⟪ S .sym pf ⟫ ⟪ pf ⟫ .idxf-eq .func-eq (D .fobj (sOf i) .idx .refl)))
              (D .fobj (sOf i) .idx .trans
                (D .fmor-cong {f₁ = ⟪ S .trans pf (S .sym pf) ⟫} {f₂ = ⟪ S .refl ⟫} tt .idxf-eq .func-eq (D .fobj (sOf i) .idx .refl))
                (D .fmor-id .idxf-eq .func-eq (D .fobj (sOf i) .idx .refl)))
      eq s .famf-eq .transf-eq {i , pf} =
        ≈-transC (∘-cong₂C (≈-transC id-leftC (∘-cong₂C (≈-transC id-leftC (≈-transC id-leftC (∘-cong₂C id-leftC))))))
          (≈-transC (∘-cong₂C (∘-cong₂C (≈-symC (assocC _ _ _))))
            (≈-transC (∘-cong₂C (≈-symC (assocC _ _ _)))
              (≈-transC (≈-symC (assocC _ _ _))
                (≈-transC (∘-cong₁C roundtrip)
                  (≈-transC id-leftC
                    (≈-symC (≈-transC id-leftC (≈-transC (∘-cong₂C (≈-transC id-leftC id-leftC)) id-rightC))))))))
        where
          w : x .idx .Carrier
          w = g .idxf .func i

          ŝ : (∐ S D) .idx .Carrier
          ŝ = s , D .fmor ⟪ pf ⟫ .idxf .func (dOf i)

          symapex : (∐ S D) .idx ._≈_ (p .func i) ŝ
          symapex = pf , D .fobj s .idx .refl

          q₃ : x .idx ._≈_ (f .fwd .idxf .func (p .func i)) (f .fwd .idxf .func ŝ)
          q₃ = f .fwd .idxf .func-resp-≈ symapex

          EQ : x .idx ._≈_ (f .fwd .idxf .func ŝ) w
          EQ = x .idx .trans (x .idx .sym q₃) (f .fwd∘bwd≈id .idxf-eq .func-eq (x .idx .refl {w}))

          -- Transport of leg as transport in coproduct, up to transport along reflexivity
          insert : D .fmor ⟪ pf ⟫ .famf .transf (dOf i) ≈C (∐ S D) .fam .indexed-family.Fam.subst symapex
          insert = ≈-symC (≈-transC (∘-cong₁C (D .fobj s .fam .indexed-family.Fam.refl*)) id-leftC)

          -- Identity on summand, by naturality and inverse law of isomorphism
          roundtrip : (x .fam .indexed-family.Fam.subst EQ
                        ∘C (f .fwd .famf .transf ŝ
                          ∘C (D .fmor ⟪ pf ⟫ .famf .transf (dOf i) ∘C f .bwd .famf .transf w)))
                      ≈C idC (x .fam .indexed-family.Fam.fm w)
          roundtrip =
            ≈-transC (∘-cong₂C (∘-cong₂C (∘-cong₁C insert)))
              (≈-transC (∘-cong₂C (≈-symC (assocC _ _ _)))
                (≈-transC (∘-cong₂C (∘-cong₁C (f .fwd .famf .natural symapex)))
                  (≈-transC (∘-cong₂C (assocC _ _ _))
                    (≈-transC (≈-symC (assocC _ _ _))
                      (≈-transC (∘-cong₁C (≈-symC (x .fam .indexed-family.Fam.trans* EQ q₃)))
                        (≈-transC (∘-cong₂C (≈-symC id-leftC))
                          (f .fwd∘bwd≈id .famf-eq .transf-eq {w})))))))
