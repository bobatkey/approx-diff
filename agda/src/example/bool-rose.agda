{-# OPTIONS --prop --postfix-projections --safe #-}

-- Backward analysis of rose tree over self-dual Boolean algebras

module example.bool-rose where

open import example.bool
import Data.Fin as Fin

-- Rose tree node 1 [node 2 [], node 3 []]; fold exercises nested recursion over children lists
rose-input : ⟦ rose ⟧ty (λ ()) .idx .Carrier
rose-input =
  T.sup (1 , T.sup (inj₂ (T.sup (2 , T.sup (inj₁ (lift ·))) ,
             T.sup (inj₂ (T.sup (3 , T.sup (inj₁ (lift ·))) , T.sup (inj₁ (lift ·)))))))

rose-input-ty : first-order rose
rose-input-ty = μ (base number [×] μ (unit [+] (var (Fin.suc Fin.zero) [×] var Fin.zero)))

rose-bwd-slice : _
rose-bwd-slice =
  to-gal (𝟘 ⊕ ty₀ rose-input-ty rose-input) (ty₀ (base number) 0)
         (mor rose-query (_ , rose-input)) .right .fun ⊥

-- Summing needs every number in tree
rose-test : rose-bwd-slice ≡ (lift · , ⊥ , (⊥ , _) , (⊥ , _) , _)
rose-test = refl
