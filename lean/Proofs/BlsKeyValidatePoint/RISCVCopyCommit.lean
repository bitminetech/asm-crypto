import Proofs.BlsKeyValidatePoint.RISCVFinish

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees ScheduledCode)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_exec restricted_scope)
open Crypto.BlsG1Uncompress.RISCV64 (readPoint)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded public_fragment)
open Crypto.BlsFp12Conjugate (copiedRegion copied_word copied_outside copyWords slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength CodeLoaded)

theorem copy_args_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (dst : s.reg 18#5 = t.reg 18#5) : observations copyArgs s = observations copyArgs t := by
  have flow : PublicFlow [2#5,18#5,0#5] s t := ⟨pc, fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact sp
    · exact dst
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩
  exact (public_fragment (ops := copyArgs) (selected := []) (by decide +kernel) flow).1

theorem copy_reads_point (mem : Crypto.RISCV64.Memory) (dst src : Addr) :
    readPoint (copyWords mem dst src 18) dst = readPoint mem src := by
  have field (off : Nat) (fit : off + 6 ≤ 18) :
      BlsFpNeg.ARM64.readWords (copyWords mem dst src 18) (dst + BitVec.ofNat 64 (8 * off)) =
        BlsFpNeg.ARM64.readWords mem (src + BitVec.ofNat 64 (8 * off)) := by
    have atWord (i : Nat) (hi : i < 6) :
        (copyWords mem dst src 18).read64 (dst + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * i)) =
          mem.read64 (src + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * i)) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      exact copied_word mem dst src 18 (off + i) (by omega) (by decide)
    have w0 := atWord 0 (by decide)
    simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    have w1 : (copyWords mem dst src 18).read64 (dst + BitVec.ofNat 64 (8 * off) + 8) =
        mem.read64 (src + BitVec.ofNat 64 (8 * off) + 8) := atWord 1 (by decide)
    have w2 : (copyWords mem dst src 18).read64 (dst + BitVec.ofNat 64 (8 * off) + 16) =
        mem.read64 (src + BitVec.ofNat 64 (8 * off) + 16) := atWord 2 (by decide)
    have w3 : (copyWords mem dst src 18).read64 (dst + BitVec.ofNat 64 (8 * off) + 24) =
        mem.read64 (src + BitVec.ofNat 64 (8 * off) + 24) := atWord 3 (by decide)
    have w4 : (copyWords mem dst src 18).read64 (dst + BitVec.ofNat 64 (8 * off) + 32) =
        mem.read64 (src + BitVec.ofNat 64 (8 * off) + 32) := atWord 4 (by decide)
    have w5 : (copyWords mem dst src 18).read64 (dst + BitVec.ofNat 64 (8 * off) + 40) =
        mem.read64 (src + BitVec.ofNat 64 (8 * off) + 40) := atWord 5 (by decide)
    simp only [BlsFpNeg.ARM64.readWords, w0, w1, w2, w3, w4, w5]
  have x := field 0 (by decide)
  have y := field 6 (by decide)
  have z := field 12 (by decide)
  simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
  simp only [readPoint, x, show _ = _ from y, show _ = _ from z]

theorem same_point_cells {a b : CPU} {whereAt : Addr} (valid : (copiedRegion whereAt 18).Valid)
    (same : ∀ p, (copiedRegion whereAt 18).Contains p → a.mem.cells p = b.mem.cells p) :
    readPoint a.mem whereAt = readPoint b.mem whereAt := by
  have field (off : Nat) (fit : off+48 ≤ 144) :
      BlsFpNeg.ARM64.readWords a.mem (whereAt + BitVec.ofNat 64 off) =
        BlsFpNeg.ARM64.readWords b.mem (whereAt + BitVec.ofNat 64 off) := by
    apply Crypto.BlsFp12Conjugate.words_agree _ _
      (slice_valid (copiedRegion whereAt 18) off 48 valid fit (by decide))
    intro p hp
    exact same p (slice_inside (copiedRegion whereAt 18) off 48 valid fit (by decide) p hp)
  have x := field 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
  simp only [readPoint, x, field 48 (by decide), field 96 (by decide)]

structure CopyReady (initial s : CPU) : Prop where
  source : s.reg 29#5 = (pointSlot initial).base
  destination : s.reg 30#5 = initial.reg 11#5
  count : s.reg 7#5 = 18#64
  stack : s.reg 2#5 = initial.reg 2#5 - 272#64

structure Copied (initial s t : CPU) (base : Addr) : Prop where
  pc : t.pc = base + 106#64
  stack : t.reg 2#5 = s.reg 2#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  point : readPoint t.mem (initial.reg 11#5) = readPoint s.mem (pointSlot initial).base
  outside : ∀ p, (scopeAt base initial).protected p → ¬(callerOutput initial).Contains p → t.mem.cells p = s.mem.cells p

theorem copy_bounds {s t : CPU} (h : CallerMemory s) (ready : CopyReady s t) :
    (copiedRegion (t.reg 29#5) 18).Valid ∧ (copiedRegion (t.reg 30#5) 18).Valid ∧
      (copiedRegion (t.reg 30#5) 18).Disjoint (copiedRegion (t.reg 29#5) 18) := by
  have v := full_stack_valid h
  rw [ready.source, ready.destination]
  refine ⟨slice_valid (fullStack s) 2496 144 v (by change 2640 ≤ 2768; decide) (by decide), h.outputValid, ?_⟩
  exact fun p hit => h.stackOutput p
    ⟨slice_inside (fullStack s) 2496 144 v (by change 2640 ≤ 2768; decide) (by decide) p hit.2, hit.1⟩

theorem retire_copy_commit {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base + 88#64) (ready : CopyReady initial s)
    (h : Resources base initial) (code : ScheduledCode env riscvInstructions base s)
    (read : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (callerOutput initial).Contains p → s.mem.canWrite p 1 = true)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (copyTrace s 18) n t ∧ Copied initial s t base := by
  obtain ⟨src,dst,apart⟩ := copy_bounds h.memory ready
  have readOne (p : Addr) (hit : (copiedRegion (s.reg 29#5) 18).Contains p) : (fullStack initial).Contains p := by
    rw [ready.source] at hit
    exact slice_inside (fullStack initial) 2496 144 (full_stack_valid h.memory)
      (by change 2640 ≤ 2768; decide) (by decide) p hit
  have writeOne (p : Addr) (hit : (copiedRegion (s.reg 30#5) 18).Contains p) : (callerOutput initial).Contains p := by
    rw [ready.destination] at hit
    exact hit
  have srcAlign : (s.reg 29#5).toNat % 8 = 0 := by
    have addr : s.reg 29#5 = s.reg 2#5 := by
      rw [ready.source, ready.stack]
      unfold pointSlot Crypto.BlsFp12Conjugate.slice fullStack
      dsimp only
      bv_omega
    rw [addr, ready.stack, BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := h.memory.room; omega)]
    have := h.memory.stackAlign
    omega
  have dstAlign : (s.reg 30#5).toNat % 8 = 0 := by rw [ready.destination]; exact h.memory.outputAlign
  have extent : (⟨base,byteLength riscvInstructions⟩ : Region).Valid := by
    have fits := code.place.window.noWrap
    change base.toNat + byteLength riscvInstructions ≤ 2^64
    omega
  have codeApart : (copiedRegion (s.reg 30#5) 18).Disjoint ⟨base,byteLength riscvInstructions⟩ := by
    intro p hit
    exact h.separated p (.inr (writeOne p hit.1)) (.inl ⟨hit.2.1, by have e := hit.2.2; change _ < base.toNat + byteLength riscvInstructions at e; change _ < base.toNat + (byteLength riscvInstructions+2); omega⟩)
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  have exec : s.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp code.place.executable j (by omega)
  have replay := copy_replay pc ready.count code.image ⟨align,exec⟩ extent src dst apart codeApart
    (fun p hit => read p (readOne p hit)) (fun p hit => write p (writeOne p hit)) srcAlign dstAlign (n := 18) (by decide)
  let clip := view (scopeAt base initial) s
  have localImage : CodeLoaded (fun p => UInt8.ofBitVec (clip.mem.read8 p)) base riscvInstructions := by
    intro j hj
    change UInt8.ofBitVec ((view (scopeAt base initial) s).mem.read8 _) = _
    rw [view_mem, restricted_read8]
    exact code.image j hj
  have localCode : CodeGrants riscvInstructions base clip :=
    ⟨align, by rw [show clip.mem = _ from view_mem _ _,restricted_exec code.held]; exact exec⟩
  have localReplay := copy_replay (s := clip) pc ready.count localImage localCode extent src dst apart codeApart
    (fun p hit => BlsG1Uncompress.RISCV64.view_read_byte (.inr (.inl (readOne p hit))) (read p (readOne p hit)))
    (fun p hit => BlsG1Uncompress.RISCV64.view_write_byte (.inr (writeOne p hit)) (write p (writeOne p hit)))
    srcAlign dstAlign (n := 18) (by decide)
  have trace : copyTrace clip 18 = copyTrace s 18 :=
    copy_trace_public (s := clip) (t := s) ready.count ready.count src dst apart src dst apart rfl rfl rfl (n := 18) (by decide)
  have owned := localReplay.borrowed_accesses (restricted_scope (scopeAt base initial) s.mem)
  rw [trace] at owned
  obtain ⟨n,t,run,view,system,agree⟩ := retire_owned_replay replay owned code h.ram board state
  have loop := copy_loop s ready.count src dst apart 18 (by decide)
  have result := same_point_cells (a := t) (b := copyLoop s 18) (whereAt := initial.reg 11#5) h.memory.outputValid
    (fun p hit => (agree.memory p (.inr (.inr hit))).symm)
  refine ⟨n,t,⟨run,view,system,owned⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact agree.pc.symm.trans (loop.pc.trans (by rw [if_pos rfl, pc]; bv_omega))
  · exact (native_agree_reg agree _).trans (loop.registers _ (by decide) (by decide) (by decide) (by decide))
  · exact (native_agree_reg agree _).trans (loop.registers _ (by decide) (by decide) (by decide) (by decide))
  · exact (native_agree_reg agree _).trans (loop.registers _ (by decide) (by decide) (by decide) (by decide))
  · rw [result,loop.memory]
    change readPoint (copyWords s.mem (s.reg 30#5) (s.reg 29#5) 18) (initial.reg 11#5) = _
    rw [ready.source, ready.destination]
    exact copy_reads_point _ _ _
  · intro p held outside
    apply (agree.memory p held).symm.trans
    rw [loop.memory]
    exact copied_outside _ _ _ _ dst p (fun hit => outside (writeOne p hit))

end Crypto.BlsKeyValidatePoint.RISCV64
