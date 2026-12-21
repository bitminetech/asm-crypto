import Proofs.KzgVerifyCellKzgProofBatch.X86SearchInitial

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

namespace Spill

def scaled (s : Cpu) := X86.step multiply s

structure At (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base + 350#64
  image : Installed c s
  live : s.ms = none
  grant : PermittedAccesses c.auth s multiply (operand s)

variable {c : Context} {s t : Cpu}

theorem At.keep (h : At c s) : Arrays.Keep s (scaled s) := by
  rw [scaled,multiply,step_imulr _ _ _ _ h.live rfl rfl]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne]

theorem At.reset (h : At c s) (grant : Block.Allowed c .reset (scaled s)) :
    Block.At c .reset (scaled s) := by
  obtain ⟨pc,live,mem,_⟩ := effect h.live
  have start : (scaled s).rip = c.base + BitVec.ofNat 64 (Block.offset .reset) := by
    rw [scaled,pc,h.pc,BitVec.add_assoc]
    rfl
  exact ⟨start,Blocks.sameImage h.image mem,live,Block.grants .reset start live trivial grant⟩

theorem At.paired (h : At c s) (g : At c t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (scaled s) ∧ Path c t log (scaled t) ∧ log.length = 1 := by
  have eq : [(s.rip,multiply,operand s)] = [(t.rip,multiply,operand t)] := by
    rw [h.pc,g.pc,operand,operand,slot,slot,sp]
  exact ⟨_,replay h.pc h.image h.live h.grant,
    eq.symm ▸ replay g.pc g.image g.live g.grant,rfl⟩

#print axioms At.keep
#print axioms At.reset
#print axioms At.paired
end Spill
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
