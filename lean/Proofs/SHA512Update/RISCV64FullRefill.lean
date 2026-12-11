import Proofs.SHA512Update.RISCV64RefillControl
import Proofs.SHA512Blocks.RISCV64OrdinaryTailEntry

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg Access Branch Instruction)
open Crypto.Poly1305.RISCV64 (Op execute publicPath PublicFlow)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess)
open Crypto.SHA512Blocks.RISCV64 (Subcall returned snapshot)
open Crypto.SHA512Blocks.RISCV64.Caller (storeCount pointCount countDispatch)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Blocks (readState sha512Blocks)
open Crypto.SHA512Block.RISCV64 (wordOffset)

structure BufferPlacement (site : BufferSite) (s : CPU) : Prop where
  args : SegmentAccess site.argsImage bufferArgs s (execute bufferArgs s)
  dispatch : SegmentAccess site.callImage site.callCode (execute bufferArgs s) (site.enter s)
  compressor : Subcall (site.enter s) 1#64

theorem BufferSite.entry_registers (site : BufferSite) (s : CPU) :
    (site.enter s).reg 8#5 = s.reg 8#5 ∧ (site.enter s).reg 9#5 = s.reg 9#5 ∧
      (site.enter s).reg 18#5 = s.reg 18#5 := by
  cases site <;>
    simp (config := {decide := true}) [BufferSite.enter, BufferSite.callCode, bufferArgs, storeCount,
      pointCount, countDispatch, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]

theorem BufferSite.entry_memory (site : BufferSite) (s : CPU) :
    (site.enter s).mem = s.mem.write64 (s.reg 2#5 + 104#64) 1#64 := by
  cases site <;>
    simp (config := {decide := true}) [BufferSite.enter, BufferSite.callCode, bufferArgs, storeCount,
      pointCount, countDispatch, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg,
      Crypto.RISCV64.Width.store]

structure BufferResult (s out : CPU) : Prop where
  source : out.reg 9#5 = s.reg 9#5
  context : out.reg 8#5 = s.reg 8#5
  remaining : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

theorem BufferSite.resume_effect (site : BufferSite) {s : CPU} {base : Addr}
    (h : BufferPlacement site s) (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    BufferResult s (returned (site.enter s) 1) ∧
      (returned (site.enter s) 1).pc = base + BitVec.ofNat 64 (site.offset + 16) := by
  have abi := h.compressor.abi
  have a := site.enter_effect pc
  have r := site.entry_registers s
  exact ⟨⟨(abi.saved 2).trans r.2.1, (abi.saved 1).trans r.1, (abi.saved 3).trans r.2.2,
    abi.stack.trans a.stack⟩, abi.pc.trans a.ret⟩

def refillEntry (s : CPU) (n : Nat) := BufferSite.refill.enter (refillRouted s n)
def refillResume (s : CPU) (n : Nat) := returned (refillEntry s n) 1
def refillAligned (s : CPU) (n : Nat) := execute alignmentGate (refillResume s n)

structure FullRefill (base : Addr) (s : CPU) (n : Nat) where
  refill : RefillPlan base s n
  full : 128 ≤ (s.reg 19#5 + BitVec.ofNat 64 n).toNat
  call : BufferPlacement .refill (refillRouted s n)
  route : SegmentAccess alignmentGateImage alignmentGate (refillResume s n) (refillAligned s n)

structure FullRefillResult (s out : CPU) (n : Nat) : Prop where
  source : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n
  context : out.reg 8#5 = s.reg 8#5
  remaining : out.reg 18#5 = s.reg 18#5 - BitVec.ofNat 64 n
  stack : out.reg 2#5 = s.reg 2#5

theorem full_refill_resume {base : Addr} {s : CPU} {n : Nat} (g : FullRefill base s n) :
    FullRefillResult s (refillResume s n) n ∧ (refillResume s n).pc = base + 130#64 := by
  obtain ⟨buf, pc⟩ := refill_routed_effect g.refill
  rw [if_neg (Nat.not_lt.mpr g.full)] at pc
  have args := BufferSite.refill.resume_effect g.call pc
  exact ⟨⟨args.1.source.trans buf.source, args.1.context.trans buf.context,
    args.1.remaining.trans buf.remaining, args.1.stack.trans buf.stack⟩, args.2⟩

theorem full_refill_route {base : Addr} {s : CPU} {n : Nat} (g : FullRefill base s n) :
    FullRefillResult s (refillAligned s n) n ∧
      (refillAligned s n).pc = base +
        (if (s.reg 9#5 + BitVec.ofNat 64 n) &&& 7#64 = 0#64 then 138#64 else 222#64) := by
  obtain ⟨core, pc⟩ := full_refill_resume g
  have h : refillAligned s n = _ := alignment_gate_effect (refillResume s n)
  have keep (r : Reg) (a : r ≠ 5#5) :
      (refillAligned s n).reg r = (refillResume s n).reg r := by
    rw [h, Crypto.RISCV64.reg_put, if_neg a, Crypto.RISCV64.reg_advance]
    by_cases z : r = 0#5
    · subst r
      simp [show (refillResume s n).reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero _]
    · rw [if_neg (show r ≠ 0 from z)]
  refine ⟨⟨(keep 9 (by decide)).trans core.source, (keep 8 (by decide)).trans core.context,
    (keep 18 (by decide)).trans core.remaining, (keep 2 (by decide)).trans core.stack⟩, ?_⟩
  rw [h, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, core.source]
  split <;> simp only [BitVec.add_assoc] <;> rfl

private theorem alignment_observed (s : CPU) :
    observePolyCode alignmentGate s = [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4]] := rfl

theorem full_refill_matched {base : Addr} {a b : BorrowScope} {s t : CPU} {n : Nat}
    (left : FullRefill base s n) (right : FullRefill base t n)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow refillKnown s t) :
    ∃ es, BorrowedSailTrace a.protected s es (refillAligned s n) ∧
      BorrowedSailTrace b.protected t es (refillAligned t n) ∧ es.length ≤ 32 * n + 16600 := by
  obtain ⟨_, fs, ft, fillCost⟩ := refill_routed_matched left.refill right.refill rs rt same
  obtain ⟨xs, ps⟩ := refill_routed_effect left.refill
  obtain ⟨xt, pt⟩ := refill_routed_effect right.refill
  rw [if_neg (Nat.not_lt.mpr left.full)] at ps
  rw [if_neg (Nat.not_lt.mpr right.full)] at pt
  have args : PublicFlow [0, 2, 8] (refillRouted s n) (refillRouted t n) := by
    refine ⟨ps.trans pt.symm, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact xs.stack.trans ((same.regs 2 (by decide)).trans xt.stack.symm)
    · exact xs.context.trans ((same.regs 8 (by decide)).trans xt.context.symm)
  obtain ⟨_, cs, ct, coreCost⟩ := BufferSite.refill.compression_matched left.call.args right.call.args
    left.call.dispatch right.call.dispatch left.call.compressor right.call.compressor
    (rs.preserved fs.permissions) (rt.preserved ft.permissions) args
  have ls := fs.append cs
  have lt := ft.append ct
  have pc := (full_refill_resume left).2.trans (full_refill_resume right).2.symm
  have obs : observePolyCode alignmentGate (refillResume s n) =
      observePolyCode alignmentGate (refillResume t n) := by rw [alignment_observed, alignment_observed, pc]
  have ss := borrowedSegment_observed left.route alignmentGate_checked.1 alignmentGate_checked.2
    alignmentGate_decode (rs.preserved ls.permissions)
  have st := borrowedSegment_observed right.route alignmentGate_checked.1 alignmentGate_checked.2
    alignmentGate_decode (rt.preserved lt.permissions)
  rw [← obs] at st
  refine ⟨_, ls.append ss, lt.append st, ?_⟩
  simp only [List.length_append, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
  have : alignmentGate.length ≤ 82 := by decide +kernel
  omega

theorem full_refill_compression {base : Addr} {s : CPU} {n : Nat} (g : FullRefill base s n) (i : Fin 8) :
    (refillAligned s n).mem.read64 (s.reg 8#5 + wordOffset i.val) =
      (sha512Blocks (readState (snapshot (refillEntry s n) 1#64).state)
        (snapshot (refillEntry s n) 1#64).data.toArray 1).2.words.get i := by
  obtain ⟨buf, pc⟩ := refill_routed_effect g.refill
  rw [if_neg (Nat.not_lt.mpr g.full)] at pc
  have entry := BufferSite.refill.enter_effect pc
  have mem : (refillAligned s n).mem = (refillResume s n).mem := by
    unfold refillAligned
    rw [alignment_gate_effect, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  have h := (g.call.compressor.reference i).2
  have key : (refillEntry s n).reg 10#5 = s.reg 8#5 := entry.context.trans buf.context
  rw [mem, ← key]
  exact h

end Crypto.SHA512Update.RISCV64
