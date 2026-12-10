import Proofs.BlsG1Mul.X86ADXSelectPrepared

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents localAccesses)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem mask_events (s : Cpu) : dataEvents maskInstructions s = some [] := by
  have one (u : Cpu) : localAccesses u maskLow = some [] := rfl
  have two (u : Cpu) : localAccesses u negate = some [] := rfl
  have three (u : Cpu) : localAccesses u resetCursor = some [] := rfl
  simp only [maskInstructions,dataEvents,one,two,three,Option.bind_some,Option.map_some,List.nil_append]

theorem prepare_bit_public (a b : Cpu) (i : Fin 256)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (counterA : a.regs.get .r12 = BitVec.ofNat 64 i.val)
    (counterB : b.regs.get .r12 = BitVec.ofNat 64 i.val)
    (addressA : canonical (scalarLimb a i) = true)
    (addressB : canonical (scalarLimb b i) = true)
    (endA : canonical (scalarLimb a i + 7#64) = true)
    (endB : canonical (scalarLimb b i + 7#64) = true)
    (pc : a.rip = b.rip) (scalar : a.regs.get .r13 = b.regs.get .r13) :
    parentTrace inspect a ++ parentTrace maskInstructions (execute inspect a) =
      parentTrace inspect b ++ parentTrace maskInstructions (execute inspect b) := by
  have ia := inspect_effect a i liveA counterA addressA endA
  have ib := inspect_effect b i liveB counterB addressB endB
  have ea := inspect_data a i liveA counterA
  have eb := inspect_data b i liveB counterB
  have sameLimb : scalarLimb a i = scalarLimb b i := by simp [scalarLimb,scalar]
  rw [← sameLimb] at eb
  have first := fragment_public_of_defined inspect_checked.1 pc ia.live ib.live ea eb
  have next : (execute inspect a).rip = (execute inspect b).rip := by rw [ia.pc,ib.pc,pc]
  have ma := mask_effect (execute inspect a) ia.live
  have mb := mask_effect (execute inspect b) ib.live
  have second := fragment_public_of_defined inspect_checked.2 next ma.2.2.2.2.1 mb.2.2.2.2.1
    (mask_events (execute inspect a)) (mask_events (execute inspect b))
  rw [first,second]

#print axioms prepare_bit_public
end Crypto.BlsG1Mul.Standard.X86_64.ADX
