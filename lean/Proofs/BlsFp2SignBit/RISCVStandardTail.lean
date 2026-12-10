import Proofs.BlsFp2SignBit.RISCVStandardSaved

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (execute fragment_replay Replay Op align_link)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64 (savedReg)

variable {base : Addr} {c : Invocation base}

def finished (s : CPU) := returned (selected s)

structure TailResult (c : Invocation base) (out : CPU) : Prop where
  word : out.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)

structure TailReplay (base : Addr) (s : CPU)
    (prepare loop select exit : List (List Access)) : Prop where
  start : Replay executable base s prepareFold prepare (execute prepareFold s)
  scan : Replay executable base (execute prepareFold s) (foldCode 6) loop (reduced s)
  choose : Replay executable base (reduced s) selectSign select (selected s)
  restore : Replay executable base (selected s) restore exit (finished s)

theorem TailReplay.linked {s : CPU} {p l q r : List (List Access)} (run : TailReplay base s p l q r) :
    LinkedRun base s (p ++ l ++ q ++ r) (finished s) := by
  rw [List.append_assoc, List.append_assoc]
  have last : LinkedRun base (selected s) (r ++ []) (finished s) :=
    .segment (image := .wrapper) run.restore (.done _)
  rw [List.append_nil] at last
  exact .segment (image := .wrapper) run.start
    (.segment (image := .wrapper) run.scan (.segment (image := .wrapper) run.choose last))

private theorem reduction_exec (s : CPU) :
    execute (foldCode 6) (execute prepareFold s) = reduced s :=
  (Crypto.X25519.Add.RISCV64.execute_append _ _ _).symm

private theorem selection_exec (s : CPU) : execute selectSign (reduced s) = selected s := rfl

private theorem final_exec (s : CPU) : execute restore (selected s) = finished s := return_effect _

private theorem result_of_restore (c : Invocation base) (u : CPU) (sp : u.reg 2#5 = frameBase c.cpu)
    (word : u.mem.read64 (outputRegion c.cpu).base =
      reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes)
    (saved : ∀ i : Fin 13, u.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (savedReg i)) :
    TailResult c (returned u) := by
  have restored (i : Fin 13) : (returned u).reg (savedReg i) = c.cpu.reg (savedReg i) := by
    rw [return_saved, sp, BitVec.ofNat_add, ← BitVec.add_assoc, ← saved_address]
    exact saved i
  refine ⟨?_, return_status u, ?_, ?_, restored⟩
  · rw [return_memory]
    exact word
  · change (Crypto.BlsFpSignBit.RISCV64.StandardCall.mark u).mem.read64
      ((Crypto.BlsFpSignBit.RISCV64.StandardCall.mark u).reg 2#5 + 16#64) &&& (-2#64) = _
    rw [Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_memory,
      Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_stack, sp, ← saved_address]
    have link := saved (0 : Fin 13)
    change u.mem.read64 ((savedFrame c.cpu).base + 0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact align_link _ c.returnAlign
  · rw [return_stack, sp, frameBase, BitVec.sub_add_cancel]

private theorem final_result {c : Invocation base} {s : CPU} (facts : SelectFacts c s (selected s))
    (saved : ∀ i : Fin 13, (selected s).mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (savedReg i)) :
    TailResult c (finished s) :=
  result_of_restore c _ facts.sp facts.word saved

attribute [local irreducible] selected reduced finished

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7500000 in
private theorem scan_native {s : CPU} {prior : List (List Access)} (path : LinkedRun base c.cpu prior s)
    (ready : BeforeSelect c s) :
    ∃ p l, Replay executable base s prepareFold p (execute prepareFold s) ∧
      Replay executable base (execute prepareFold s) (foldCode 6) l (reduced s) := by
  obtain ⟨p, first⟩ := fragment_replay preparation_checked ready.pc
    (c.keeps_image path .wrapper) (keep_wrapper path) (prepare_grants s)
  have next := prepare_effect s
  have loopPC : (execute prepareFold s).pc = base + 58#64 := by rw [next.pc, ready.pc, BitVec.add_assoc]; rfl
  obtain ⟨active, grants⟩ := first.keeps_code (c.keeps_image path .wrapper) (keep_wrapper path)
  obtain ⟨l, loop⟩ := loop_native base _ 6 (by decide) loopPC next.count active grants (loop_reads path ready)
  rw [reduction_exec] at loop
  exact ⟨p, l, first, loop⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7500000 in
theorem tail_native {s : CPU} {prior : List (List Access)} (path : LinkedRun base c.cpu prior s)
    (ready : BeforeSelect c s)
    (saved : ∀ i : Fin 13, (selected s).mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (savedReg i)) :
    ∃ p l q r, TailReplay base s p l q r ∧ TailResult c (finished s) := by
  have facts := select_facts path ready
  obtain ⟨p, l, first, loops⟩ := scan_native path ready
  obtain ⟨active, grants⟩ := first.keeps_code (c.keeps_image path .wrapper) (keep_wrapper path)
  obtain ⟨code, rights⟩ := loops.keeps_code active grants
  have highPC : (reduced s).pc = base + 74#64 := by rw [(reduce_effect s).pc, ready.pc, BitVec.add_assoc]; rfl
  obtain ⟨q, out⟩ := fragment_replay selection_checked highPC code rights (select_grants path ready)
  rw [selection_exec] at out
  obtain ⟨finalCode, finalRights⟩ := out.keeps_code code rights
  have mid : LinkedRun base s (p ++ (l ++ (q ++ []))) (selected s) := .segment (image := .wrapper) first
    (.segment (image := .wrapper) loops (.segment (image := .wrapper) out (.done _)))
  obtain ⟨r, ret⟩ := fragment_replay restore_checked facts.pc finalCode finalRights
    (restore_grants (path.append mid) facts.sp)
  rw [final_exec] at ret
  exact ⟨p, l, q, r, ⟨first, loops, out, ret⟩, final_result facts saved⟩

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
