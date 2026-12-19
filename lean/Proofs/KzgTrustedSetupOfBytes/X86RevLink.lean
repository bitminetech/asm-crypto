import Proofs.KzgTrustedSetupOfBytes.X86Reverse

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd readQ addRR)
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

open Crypto.BlsXmd.X86_64 (branch)
open Crypto.Poly1305.X86_64 (execute_append)

def tailOps : List Instr :=
  [⟨.bin .sub .d (.reg .rcx) (.imm 1),3⟩,⟨.jcc .ne (-20#64),2⟩]

theorem tail_ops : reverseBody = bitOps ++ tailOps := rfl

theorem decrement (s : Cpu) (live : s.ms = none) (n : Fin 12)
    (count : s.regs.get .rcx = BitVec.ofNat 64 (n.val+1))
    (can : canonical (s.rip-15#64) = true) :
    let t := execute tailOps s
    t.rip = (if n.val = 0 then s.rip+5#64 else s.rip-15#64) ∧
    t.regs = s.regs.set .rcx (BitVec.ofNat 64 n.val) ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [tailOps,execute,List.foldl_cons,List.foldl_nil]
  rw [step_sub_reg_imm .d .rcx 1 live]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc,BitVec.sub_eq_add_neg] using can)]
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.writeView,
    Value.trunc,Size.mask,Cpu.getReg,count,live,
    BitVec.add_assoc,BitVec.sub_eq_add_neg]
  have f : ∀ j : Fin 12, ((BitVec.ofNat 64 (j.val+1) &&& 4294967295#64) +
      18446744073709551615#64 &&& 4294967295#64 &&& 4294967295#64) =
      BitVec.ofNat 64 j.val := by decide +kernel
  have g : ∀ j : Fin 12, BitVec.ofNat 64 j.val = 0#64 ↔ j = 0 := by decide +kernel
  simp only [f, g, and_self]

#print axioms tail_ops
#print axioms decrement

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
