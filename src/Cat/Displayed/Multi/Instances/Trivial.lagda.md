<!--
```agda
open import Cat.Displayed.Multi.Base
open import Cat.Instances.Dist
open import Cat.Instances.Dist.Properties
open import Cat.Morphism.Factorisation
open import Cat.Morphism.Factorisation.Orthogonal
open import Cat.Functor.WideSubcategory
open import Cat.Prelude

import Cat.Displayed.Cocartesian as Coc
import Cat.Displayed.Reasoning as DR
import Cat.Displayed.Morphism as DM
import Cat.Reasoning as Cr
import Cat.Displayed.Instances.Identity as Id
import Cat.Displayed.Instances.WideSubcategory as W
```
-->

```agda
module Cat.Displayed.Multi.Instances.Trivial where
```

```agda
open Multicat using (disp; lift-inert; is-multi)
open Multicat-over using  (idx-is-eqv; ↑; cocart-proj)
open Id Dist
free?M : Multicat lzero lzero
free?M .disp =  IdD
free?M .lift-inert f _ tt = IdD-opfibration f tt  
free?M .is-multi .idx-is-eqv .is-eqv v = hlevel 0
free?M .is-multi .↑ C[_] = tt
free?M .is-multi .cocart-proj C[_] k = record where
  hom' = tt
  cocartesian = idd-is-cocartesian 

open module dist-ofs = is-ofs inert-active-is-ofs
open W Dist dist-ofs.L-subcat
open Coc Wide-disp
open DR Wide-disp
open DM Wide-disp
open Cr Dist

TrivialM : Multicat lzero lzero
TrivialM .disp =  Wide-disp
TrivialM .lift-inert f p tt = record where
  lifting = p
  cocartesian = cc
  where
  open is-cocartesian
  cc : is-cocartesian _ _
  cc .universal m q = L-cancelr {f = f} {m} q p 
  cc .commutes m q = prop!
  cc .unique m q = prop!
TrivialM .is-multi .idx-is-eqv {f = f} =  prop-ext! _ (inert-ρ→inert {f = f}) .snd
TrivialM .is-multi .↑ C[_] = tt
TrivialM .is-multi .cocart-proj C[_] k = record where
  hom' = ρ-inert 
  open is-cocartesian
  cocartesian = λ  where
    .universal m q → L-cancelr {f = ρ[ k ]} {m} q ρ-inert
    .commutes m q → prop!
    .unique m q → prop! 
```
