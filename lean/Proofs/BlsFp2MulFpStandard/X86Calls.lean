import Proofs.BlsFp2MulFpStandard.X86Stages

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.P256.ModAdd.X86_64 (loaded Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add.X86_64 (args withArguments args_effect remembered keepPointers upper_grants)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp6Mul.X86_64 (Subset)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

structure Positioned {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callOffset hi)
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64
  live : s.ms = none
  left : s.regs.get .rdi = (lane (left c.cpu) hi).base
  right : s.regs.get .rsi = (right c.cpu).base
  result : s.regs.get .rdx = (lane (dst c.cpu) hi).base

theorem entered_position {sha : Bool} {base : Val} (c : Call sha base) :
    Positioned c false (entered c.cpu) := by
  refine ⟨by rw [entry_pc, c.pc], enter_stack _, (entry_live _).trans c.live, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entered, spills, saveRegister, remembered, lane, offset,
      Crypto.HMACSHA256.regionSlice, left, right, dst, Regs.get_set_ne]

theorem words_same (s t : Cpu) (r : Region) (length : r.bytes = 48) (valid : r.Valid)
    (holds : ∀ p, r.Contains p → t.mem.read p = s.mem.read p) : memoryWords t r.base = memoryWords s r.base := by
  have word (off : Nat) (fits : off + 8 ≤ 48) :
      t.mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact holds _ (caller_region_contains_offset r valid _ (by omega))
  have w0 := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have w1 : t.mem.readSize .q (r.base + 8) = s.mem.readSize .q (r.base + 8) := word 8 (by decide)
  have w2 : t.mem.readSize .q (r.base + 16) = s.mem.readSize .q (r.base + 16) := word 16 (by decide)
  have w3 : t.mem.readSize .q (r.base + 24) = s.mem.readSize .q (r.base + 24) := word 24 (by decide)
  have w4 : t.mem.readSize .q (r.base + 32) = s.mem.readSize .q (r.base + 32) := word 32 (by decide)
  have w5 : t.mem.readSize .q (r.base + 40) = s.mem.readSize .q (r.base + 40) := word 40 (by decide)
  unfold memoryWords
  rw [w0, w1, w2, w3, w4, w5]

structure Ready {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) (s : Cpu) : Prop where
  pc : s.rip = childBase sha base
  code : loaded (imageBytes sha (scalarImage sha)) (childBase sha base) s
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 32#64
  returnMatches : s.mem.readSize .q (s.regs.get .rsp) = resume base hi
  returnCanonical : canonical (resume base hi) = true
  a : s.regs.get .rdi = (lane (left c.cpu) hi).base
  b : s.regs.get .rsi = (right c.cpu).base
  out : s.regs.get .rdx = (lane (dst c.cpu) hi).base
  valueA : memoryWords s (lane (left c.cpu) hi).base = memoryWords c.cpu (lane (left c.cpu) hi).base
  valueB : memoryWords s (right c.cpu).base = memoryWords c.cpu (right c.cpu).base
  poolMatches : memoryWords s (pool sha base).base = modulusWords
  inverseMatches : s.mem.readSize .q ((pool sha base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem ready_from_path {sha : Bool} {base : Val} (c : Call sha base) {hi : Bool} {s : Cpu}
    {before : List Crypto.X86_64.Event} (path : LinkedReplay (family sha base) (clipped c) c.cpu before s)
    (placed : Positioned c hi s) :
    LinkedReplay (family sha base) (clipped c) s [callEvent sha hi s] (invoked sha base hi s) ∧
      Ready c hi (invoked sha base hi s) := by
  have wrapperAuthority : Crypto.X86_64.Linked.CodeAuthority (imageBytes sha .wrapper)
      (imageAddress sha base .wrapper) (clipped c) :=
    ⟨(wrapper_authority c).code, executable_read_only c⟩
  have wrapper := path.keeps_code wrapperAuthority c.wrapperLoaded
  have branch := call_segment hi placed.pc wrapper placed.live (child_target c)
    (branch_grants c hi s placed.pc placed.sp)
  have complete := path.append branch
  have linked : (invoked sha base hi s).regs.get .rsp = c.cpu.regs.get .rsp - 32#64 := by
    simp [invoked, Regs.get_set_same, placed.sp, BitVec.sub_sub]
  have code := complete.keeps_code (scalar_authority c) c.scalarLoaded
  refine ⟨branch, ⟨rfl, code, placed.live, linked, branch_link _ _ _ _, resume_target c hi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (branch_preserves_reg _ _ _ _ .rdi (by decide)).trans placed.left
  · exact (branch_preserves_reg _ _ _ _ .rsi (by decide)).trans placed.right
  · exact (branch_preserves_reg _ _ _ _ .rdx (by decide)).trans placed.result
  · apply words_same _ _ _ rfl (lane_valid rfl c.leftExtent hi)
    intro p hit
    have point := lane_member rfl c.leftExtent hit
    exact complete.keeps_unwritable p (fun grant => grant.2.elim
      (fun held => c.stackLeft p ⟨held, point⟩) (fun held => c.outputLeft p ⟨held, point⟩))
  · apply words_same _ _ _ rfl c.rightExtent
    intro p point
    exact complete.keeps_unwritable p (fun grant => grant.2.elim
      (fun held => c.stackRight p ⟨held, point⟩) (fun held => c.outputRight p ⟨held, point⟩))
  · have valid := regionSlice_valid (pool sha base) 0 48 c.poolExtent
      (by cases sha <;> change 0 + 48 ≤ 56 <;> decide)
    have inv := words_same _ _ (regionSlice (pool sha base) 0 48) rfl valid (fun p point =>
      complete.keeps_unwritable p (fun grant =>
        have q := regionSlice_inside (pool sha base) 0 48 c.poolExtent
          (by cases sha <;> change 0 + 48 ≤ 56 <;> decide) p point
        grant.2.elim (fun held => c.stackPool p ⟨held, q⟩) (fun held => c.outputPool p ⟨held, q⟩)))
    change memoryWords (invoked sha base hi s) ((pool sha base).base + 0#64) = memoryWords c.cpu ((pool sha base).base + 0#64) at inv
    simp only [BitVec.add_zero] at inv
    exact inv.trans c.modulusMatches
  · refine Eq.trans (Mem.readN_congr _ _ _ 8 ?_) c.inverseMatches
    intro j hj
    have point := caller_region_contains_offset _ c.poolExtent (48 + j) (by
      cases sha <;> change 48 + j < 56 <;> omega)
    rw [BitVec.ofNat_add] at point
    rw [BitVec.add_assoc]
    exact complete.keeps_unwritable _ (fun grant => grant.2.elim
      (fun held => c.stackPool _ ⟨held, point⟩) (fun held => c.outputPool _ ⟨held, point⟩))

end Crypto.BlsFp2MulFpStandard.X86_64
