import Proofs.Secp256k1LiftX.RISCVParity

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64 (Access reg_put)
open Crypto.Poly1305.RISCV64 (Op scalar dataEvents data_grants_of_events)
def parityTrace (u : CPU) := blockTrace parityCode u

theorem parity_data (s : CPU) :
    dataEvents parityCode s = [Access.read (s.reg 2 + 96#64) .double] := by
  simp (config := {decide := true}) [parityCode,dataEvents,Op.accesses,Op.step,scalar,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,reg_put]

def matchesTag (s : CPU) := matching (UInt8.ofBitVec (keyTag s)) (yOrdinary (keyX s))

theorem Engine.keep_eq {base : BitVec 64} {s u : CPU} (e : Engine base s u (throughParity (keyX s))) :
    keep u = matchesTag s := by
  have temp := (e.holds .temporary (yOrdinary (keyX s)) rfl).1
  unfold matchesTag
  rw [← temp,← sameParity_word,keep,e.regs.stack,e.regs.tag]
  rfl

attribute [local irreducible] parityCode

theorem Invocation.parity_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace}
    (path : Replay (imagesAt base) s trace u)
    (e : Engine base s u (throughParity (keyX s)))
    (site : u.pc = base + 612#64) :
    let v := execute parityCode u
    Replay (imagesAt base) u (parityTrace u) v ∧ Engine base s v (throughParity (keyX s)) ∧
      v.pc = base + (if matchesTag s then 648#64 else 626#64) := by
  have done := parity_result u
  have grants : Crypto.Poly1305.RISCV64.DataGrants parityCode u := by
    apply data_grants_of_events
    rw [parity_data]
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact c.local_read path e.regs.stack 96 (by decide) (by decide)
  refine ⟨c.block path parity_checked site grants,?_,?_⟩
  · exact ⟨⟨done.stack.trans e.regs.stack,done.input.trans e.regs.input,done.output.trans e.regs.output,
      done.pool.trans e.regs.pool,done.tag.trans e.regs.tag⟩,
      by rw [done.memory]; exact e.frame,by rw [done.memory]; exact e.holds⟩
  · rw [done.pc,site,e.keep_eq,BitVec.add_assoc]
    split <;> rfl

end Crypto.Secp256k1.LiftX.RISCV64
