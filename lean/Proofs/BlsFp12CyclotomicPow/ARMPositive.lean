import Proofs.BlsFp12CyclotomicPow.ARMIndexed
import Proofs.BlsFp12CyclotomicPow.ARMDispatch
import Proofs.BlsFp12CyclotomicPow.ARMSeedMemory
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 850000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word copyWords copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsFp12Mul (element values toFp12 fromFp12)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)

def baseValue {base : Word} (c : Invocation base) := toFp12 (element c.cpu.mem (baseRegion c.cpu).base)

structure PositiveEntry {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 224#64
  regs : LoopRegisters c s

structure PositiveSeed {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 252#64
  regs : LoopRegisters c s
  value : values s.mem (resultRegion c.cpu).base = fromFp12 (baseValue c)

def positiveEvents (pc sp src dst : Word) : List InstructionObservation :=
  setupEvents pc sp ++ moveSeries (pc+8#64) sp src dst 72

theorem indexed_copy {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (regs : LoopRegisters c s) (back : Bool) (src : Region)
    (offset : Nat) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (small : offset+8+16 < 2^64)
    (head : Crypto.Poly1305.ARM64.checkStraightLine program offset (startCopy (pickReg back)) = true)
    (body : Crypto.Poly1305.ARM64.checkStraightLine program (offset+8) copyBody = true)
    (jump : Crypto.Poly1305.ARM64.decodeAt program (offset+8+16) = some again)
    (reg : s.readReg64 (pickReg back) = src.base)
    (source : src.Valid) (width : src.bytes = 576)
    (dis : (resultRegion c.cpu).Disjoint src)
    (read : ∀ p, src.Contains p → c.cpu.mem.canRead p 1 = true) :
    ∃ t, LinkedExecution base s (positiveEvents s.pc s.sp src.base (resultRegion c.cpu).base) t ∧
      t.pc = base + BitVec.ofNat 64 (offset+28) ∧ LoopRegisters c t ∧
      t.readReg64 .x22 = s.readReg64 .x22 ∧
      values t.mem (resultRegion c.cpu).base = values s.mem src.base := by
  let ops := startCopy (pickReg back)
  let a := runDecoded ops s
  obtain ⟨ap, zero, addr, sp, live, mem, obs⟩ := setup_move s back
  let keep := fun n : Nat => n == 18 || n == 19 || n == 20 || n == 21 || n == 22
  have safe : ops.all (preservesRegisters keep) = true := by cases back <;> decide +kernel
  have af := decoded_register_frame keep ops s safe
  have dst : a.readReg64 .x19 = (resultRegion c.cpu).base := (af.regs 19#5 rfl).trans regs.dst
  have fromReg : a.readReg64 .x11 = src.base := addr.trans reg
  have srcEq : copiedRegion (a.readReg64 .x11) 72 = src := by
    rw [fromReg]
    exact congrArg (Region.mk src.base) width.symm
  have dstEq : copiedRegion (a.readReg64 .x19) 72 = resultRegion c.cpu := by rw [dst]; rfl
  have aLive := live.trans regs.live
  have start := fragment_exact ctx head pc aLive
  have aPC : a.pc = base + BitVec.ofNat 64 (offset + 8) := by
    rw [ap, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have readable (i : Fin 72) : a.mem.canRead (a.readReg64 .x11 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem,fromReg]
    apply readable_bytes
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx.readable _ _ (read _ (caller_region_contains_offset _ source _ (by omega)))
  have writable (i : Fin 72) : a.mem.canWrite (a.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem,dst]
    apply writable_bytes
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ctx.writable _ _ (c.writeResult _ (caller_region_contains_offset _ c.resultValid _ (by
      change _ < 576
      omega)))
  obtain ⟨t,run,h⟩ := move_prefix (ctx.advance start) aLive zero _ aPC small body jump
    (dstEq.symm ▸ c.resultValid) (srcEq.symm ▸ source) (by rw [dstEq,srcEq]; exact dis) readable writable 72 le_rfl
  have memory : t.mem = copyWords s.mem (resultRegion c.cpu).base src.base 72 := by
    rw [h.mem, mem, dst, fromReg]
  have stable : SavesFrame c s t := by
    intro p hit
    rw [memory]
    exact Crypto.BlsFp12Conjugate.copied_outside s.mem (resultRegion c.cpu).base src.base 72 c.resultValid p
      (fun x => c.stackResult p ⟨save_inside c p hit, x⟩)
  have stack := h.stack.trans sp
  refine ⟨t, ?_, ?_, ⟨h.dst.trans dst, h.input.trans ((af.regs 20#5 rfl).trans regs.src),
    h.exp.trans ((af.regs 21#5 rfl).trans regs.exp), stack.trans regs.stack,
    by rw [stack]; exact regs.aligned, by unfold Arm64.State.spAligned; rw [stack]; exact regs.stackAligned,
    h.live.trans aLive, regs.saved.trans stable,
    regs.platform.trans ((platform_of_frame keep rfl safe).trans h.platform)⟩,
    h.count.trans (af.regs 22#5 rfl), ?_⟩
  · have path := start.append run
    unfold moving at path
    rwa [obs, ap, sp, fromReg, dst] at path
  · rw [h.pc,if_pos rfl,ap,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.ofNat_add]
    rfl
  · rw [memory]
    have buf := seeded_fp6 s.mem (resultRegion c.cpu).base src.base
    unfold values
    rw [show Crypto.BlsFp6Neg.readFp6 (copyWords s.mem (resultRegion c.cpu).base src.base 72)
      (resultRegion c.cpu).base = Crypto.BlsFp6Neg.readFp6 s.mem src.base by simpa using buf 0 (by decide),
      show Crypto.BlsFp6Neg.readFp6 (copyWords s.mem (resultRegion c.cpu).base src.base 72)
        ((resultRegion c.cpu).base + 288#64) = Crypto.BlsFp6Neg.readFp6 s.mem (src.base + 288#64) from buf 36 (by decide)]

theorem seed_positive {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (h : PositiveEntry c s) :
    ∃ t, LinkedExecution base s (positiveEvents s.pc s.sp (baseRegion c.cpu).base (resultRegion c.cpu).base) t ∧
      PositiveSeed c t := by
  obtain ⟨t,path,pc,regs,_,acc⟩ := indexed_copy ctx h.regs false (baseRegion c.cpu) 224 h.pc
    (by decide) straight_line_fragments.2.2.1 straight_line_fragments.2.2.2.1 branch_sites.2.2.1
    h.regs.src c.baseValid rfl c.resultBase c.readBase
  have val := acc.trans (canonical_values _ _ ctx.base_canonical)
  rw [ctx.base_value] at val
  exact ⟨t,path,pc,regs,val⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
