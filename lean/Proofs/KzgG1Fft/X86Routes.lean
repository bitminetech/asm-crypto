import Proofs.KzgG1Fft.X86Installed

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

open Session

open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul.X86_64 (Subset)

inductive Walk (adx : Bool) (base : Address) (a : Authority) :
    Cpu → Events → Cpu → Prop where
  | main {s t es} (p : LinkedReplay (mainFamily adx base) a s es t) : Walk adx base a s es t
  | reversal {s t ops es} (p : Crypto.KzgBitReversal.X86_64.Replay Crypto.KzgBitReversal.x86Instructions
      (reversalBase adx base) a s ops es t) : Walk adx base a s es t
  | scalar {s t es inner} (sub : Subset inner a)
      (p : Crypto.Kzg.FrCanonical.X86_64.LinkedReplay (receiver adx base .canonical) inner s es t) :
      Walk adx base a s es t
  | neg {s t es inner} (sub : Subset inner a)
      (p : Crypto.BlsG1Neg.X86Profiles.LinkedReplay adx (receiver adx base .neg) inner s es t) :
      Walk adx base a s es t
  | add {s t es} (profile : adx = false)
      (p : LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.family
        (receiver adx base .sum)) a s es t) : Walk adx base a s es t
  | mul {s t es} (profile : adx = false)
      (p : LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.family
        (receiver adx base .mul)) a s es t) : Walk adx base a s es t
  | addADX {s t es} (profile : adx = true)
      (p : LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family
        (receiver adx base .sum)) a s es t) : Walk adx base a s es t
  | mulADX {s t es} (profile : adx = true)
      (p : LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family
        (receiver adx base .mul)) a s es t) : Walk adx base a s es t
  | append {s t u es fs} (first : Walk adx base a s es t)
      (last : Walk adx base a t fs u) : Walk adx base a s (es ++ fs) u

def network (w : Session) : Family w where
  path b := Walk w.adx w.base (w.auth b)
  embed := .main
  append := .append
  cost := price
  enough := enough

theorem connections (w : Session) : Links (network w) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro b i es t auth h
    obtain ⟨_,_,_,p,rfl,rfl⟩ := h
    refine Walk.scalar ?_ p.linked
    rw [← auth]
    exact ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  · intro b i es t auth h
    obtain ⟨_,_,_,p,rfl,rfl⟩ := h
    refine Walk.neg ?_ p.actual
    rw [← auth]
    exact ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  · exact fun _ {_ _ _} e p => Walk.add e p
  · exact fun _ {_ _ _} e p => Walk.mul e p
  · exact fun _ {_ _ _} e p => Walk.addADX e p
  · exact fun _ {_ _ _} e p => Walk.mulADX e p

#print axioms connections

end Crypto.Kzg.G1Fft.X86_64
