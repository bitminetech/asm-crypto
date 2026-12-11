import Proofs.X25519MulStandard.X86Serial
import Proofs.X25519MulStandard.X86ProductAccess
import Proofs.X25519MulStandard.X86PostAccess

namespace Crypto.X25519.Mul.Standard.X86_64


open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses data_grants_append execute_append
  Replay CodeAuthority loaded checkFragment fragment_replay)

def inputRights (a : Authority) (s : Cpu) : Prop :=
  (∀ i : Fin 4, DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 (i.val * 8), 8⟩) ∧
  (∀ i : Fin 4, DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (i.val * 8), 8⟩)

structure Grants (a : Authority) (s : Cpu) : Prop where
  inputs : inputRights a s
  stackReads : StackReads a (stackBase s)
  stackWrites : ∀ i : Fin 8, DataPermitted a ⟨true, stackBase s + BitVec.ofNat 64 (i.val * 8), 8⟩
  output : OutputGrants a (s.regs.get .rdx)
  link : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩

theorem entry_grants (s : Cpu) (a : Authority) : DataGrants a entry s := by
  apply pure_grants
  intro i hit t
  simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem program_grants (a : Authority) (s : Cpu) (live : s.ms = none) (permissions : Grants a s)
    (leftOutside : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightOutside : SpanOutside (s.regs.get .rdi) (stackBase s)) :
    DataGrants a program s := by
  have bodyResult := body_effect s live leftOutside rightOutside
  rw [program_body, data_grants_append]
  refine ⟨?_, ?_⟩
  · let started := execute entry s
    let made := execute product started
    let scaled := execute scaledHigh made
    let added := execute addLow scaled
    let folded := execute foldTop added
    let finished := execute foldLast folded
    let stored := execute stores finished
    have entry := entry_effect s live
    have source : ProductGrants a started := by
      refine ⟨?_,?_,?_⟩ <;> intro i
      · rw [entry.left]; exact permissions.inputs.1 i
      · rw [entry.right]; exact permissions.inputs.2 i
      · rw [entry.stack]; exact permissions.stackWrites i
    have sep : SeparateScratch started := by
      constructor
      · rw [entry.left, entry.stack]; exact leftOutside
      · rw [entry.right, entry.stack]; exact rightOutside
    obtain ⟨_, prodStack, prodTarget, prodLive⟩ := product_effect started entry.zero entry.live sep
    obtain ⟨_, scaleFrame⟩ := scale_effect made prodLive
    obtain ⟨_, addFrame⟩ := low_effect scaled scaleFrame.live
    obtain ⟨_, foldFrame⟩ := top_effect added addFrame.live
    obtain ⟨_, finishFrame⟩ := last_effect folded foldFrame.live
    have stack0 : made.regs.get .rsp = stackBase s := prodStack.trans entry.stack
    have stack1 : scaled.regs.get .rsp = stackBase s := scaleFrame.stack.trans stack0
    have finalTarget : finished.regs.get .rdi = s.regs.get .rdx :=
      finishFrame.target.trans (foldFrame.target.trans (addFrame.target.trans (scaleFrame.target.trans (prodTarget.trans entry.target))))
    have g0 := entry_grants s a
    have g1 := product_grants started entry.live source
    have g2 := scale_grants made a prodLive (by rw [stack0]; exact permissions.stackReads)
    have g3 := low_grants scaled a scaleFrame.live (by rw [stack1]; exact permissions.stackReads)
    have g4 := (data_grants_append a foldTop foldLast added).mp (folds_grants added a)
    have g5 := stores_grants finished a finishFrame.live (by rw [finalTarget]; exact permissions.output)
    have g6 : DataGrants a [restore, returnOK] stored := by
      apply pure_grants
      intro i hit t
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    have code : body = Crypto.X25519.Mul.Standard.X86_64.entry ++ product ++ scaledHigh ++ addLow ++ (foldTop ++ foldLast) ++ stores ++ [restore, returnOK] := by
      simp only [body, List.append_assoc]
    rw [code]
    simp only [List.append_assoc, data_grants_append, execute_append]
    exact ⟨g0, g1, g2, g3, g4.1, g4.2, g5, g6⟩
  · refine add_grant (event := ⟨false, (execute body s).regs.get .rsp, 8⟩) ?_ ?_ trivial
    · rfl
    · rw [bodyResult.stack]
      exact permissions.link

set_option maxRecDepth 32768 in
theorem path_checked : checkFragment instructions 0 program = true := by decide +kernel

theorem native_trace {a : Authority} {base : Val} (s : Cpu) (pc : s.rip = base)
    (ready : s.ms = none) (code : loaded instructions base s)
    (codeRights : CodeAuthority instructions base a) (dataRights : Grants a s)
    (leftOutside : SpanOutside (s.regs.get .rsi) (stackBase s))
    (rightOutside : SpanOutside (s.regs.get .rdi) (stackBase s))
    (canonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (linkOutside : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdx).toNat) :
    ∃ events, Replay instructions base a s program events (execute program s) :=
  fragment_replay path_checked (by simpa using pc) code codeRights
    (program_grants a s ready dataRights leftOutside rightOutside)
    (serial_effect s ready leftOutside rightOutside canonical linkOutside).live

end Crypto.X25519.Mul.Standard.X86_64
