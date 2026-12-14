import Proofs.BlsFp12Frobenius.X86PublicAddresses

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)

def copyWordEvents (pc src dst : Val) : List Event :=
  [(pc, ⟨.mov .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩, [⟨false, src, 8⟩]),
   (pc + 3#64, ⟨.mov .q (.mem (fromReg .rdx)) (.reg .rax), 3⟩, [⟨true, dst, 8⟩]),
   (pc + 6#64, ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩, []),
   (pc + 10#64, ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩, [])]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem observed_word (s : Cpu) (live : s.ms = none) :
    observeOps copyWord s = copyWordEvents s.rip (src s) (dst s) := by
  simp only [copyWord, observeOps]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    BlsFp2Neg.X86_64.lea_reg _ .rcx .rcx 8 4 (by exact live)]
  simp (config := {decide := true}) [copyWordEvents, src, dst, wrapperAccesses, positionLoad, degreeLoad,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg,
    Regs.get_set_ne, BitVec.add_assoc]

def copyEvents (pc source target : Val) : Nat → List Event
  | 0 => []
  | n+1 => copyEvents pc source target n ++
    copyWordEvents (pc + BitVec.ofNat 64 (14*n)) (source + BitVec.ofNat 64 (8*n)) (target + BitVec.ofNat 64 (8*n))

theorem observed_copy (s : Cpu) (live : s.ms = none)
    (outFit : (copiedRegion (dst s) 6).Valid) (inFit : (copiedRegion (src s) 6).Valid)
    (separate : (copiedRegion (dst s) 6).Disjoint (copiedRegion (src s) 6)) (n : Nat) (fits : n ≤ 6) :
    observeOps (List.replicate n copyWord).flatten s = copyEvents s.rip (src s) (dst s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have before := copy_prefix s live outFit inFit (.inr separate) n (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      observe_append, ih (by omega), copyEvents]
    rw [observed_word _ before.live, before.pc, before.source, before.target]

end Crypto.BlsFp12Frobenius.X86_64
