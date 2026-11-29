{-# OPTIONS --prop --postfix-projections --safe #-}

-- Backward analysis over the self-dual Boolean algebras, via the to-gal Galois connection.
module example.bool-bwd where

open import example.bool
import Data.Fin as Fin

input : ⟦ list (base label [×] base number) ⟧ty (λ ()) .idx .Carrier
input = T.sup (inj₂ ((a , 0) , T.sup (inj₂ ((b , 1) , T.sup (inj₂ ((a , 1) , T.sup (inj₁ (lift ·))))))))

input-ty : first-order (list (base label [×] base number))
input-ty = μ (unit [+] ((base label [×] base number) [×] var Fin.zero))

bwd-slice : _ → _
bwd-slice l =
  to-gal (𝟘 ⊕ ty₀ input-ty input) (ty₀ (base number) 0)
         (mor (query l) (_ , input)) .right .fun ⊥

-- Querying 'a' needs the 1st and 3rd numbers; querying 'b' needs the 2nd.
test1 : bwd-slice a ≡ (lift · , (lift · , ⊥) , (lift · , ⊤) , (lift · , ⊥) , _)
test1 = refl
test2 : bwd-slice b ≡ (lift · , (lift · , ⊤) , (lift · , ⊥) , (lift · , ⊤) , _)
test2 = refl

-- Rose tree node 1 [node 2 [], node 3 []]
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
