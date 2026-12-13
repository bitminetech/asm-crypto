import Proofs.Poly1305.RISCV64LeafPath
import Proofs.Poly1305.RISCV64Emit

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

def emitImage : LeafImage := ⟨emitInstructions, 10#5, 11#5, 64, 16, .double⟩

abbrev emitStatePtr := emitImage.source
abbrev emitTagPtr := emitImage.target
abbrev EmitGrants := LeafGrants emitImage
abbrev SameEmitAddresses := SameLeafAddresses emitImage

theorem emitImage_size : emitImage.size = emitSize := by decide +kernel

private theorem zeroReg (s : CPU) : s.reg 0#5 = 0#64 := rfl

private def suffixImage : LeafImage := ⟨emitInstructions, 0#5, 0#5, 0, 0, .byte⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 33000000 in
private theorem emitBody_checked : checkLeafPath emitImage 0 emitBody = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 33000000 in
private theorem emitSuffix_checked : checkLeafPath suffixImage 84 emitSuffix = true := by decide +kernel

private theorem emitBody_linear : emitBody.all Op.linear = true := by decide +kernel
private theorem emitBody_length : (emitBody.map Op.width).sum = 84 := by decide +kernel

private theorem replay_join {bytes : List (Array UInt8)} {base : Addr} {s m t : CPU}
    {body suffix : List Op} {first last : List (List Access)}
    (a : Replay bytes base s body first m) (b : Replay bytes base m suffix last t) :
    Replay bytes base s (body ++ suffix) (first ++ last) t := by
  induction a with
  | nil => exact b
  | step f g _ ih => exact .step f g (ih b)

private theorem replay_split {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {body suffix : List Op} {events : List (List Access)}
    (run : Replay bytes base s (body ++ suffix) events t) :
    ∃ first last, events = first ++ last ∧
      Replay bytes base s body first (execute body s) ∧
      Replay bytes base (execute body s) suffix last t := by
  induction body generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil s, run⟩
  | cons op rest ih =>
    cases run with
    | step f g next =>
      obtain ⟨first, last, rfl, a, b⟩ := ih next
      exact ⟨_, _, rfl, .step f g a, b⟩

theorem emit_replay {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded emitInstructions base s)
    (entry : EmitGrants base s) : ∃ events, Replay emitInstructions base s emitProgram events (execute emitProgram s) := by
  obtain ⟨first, body, next, loadedAfter, retained⟩ :=
    leaf_prefix emitImage emitBody_checked emitBody_linear (by simpa using pc) code entry
  have grants : LeafGrants suffixImage base (execute emitBody s) := by
    refine ⟨retained.baseAligned, retained.codeExec, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
  obtain ⟨last, suffix⟩ := leaf_fragment suffixImage emitSuffix_checked
    (by simpa [emitBody_length] using next) loadedAfter grants
  exact ⟨_, by rw [emitProgram, execute_append]; exact replay_join body suffix⟩

set_option maxHeartbeats 3000000 in
theorem emit_public_trace {base : Addr} {s t outS outT : CPU} {left right : List (List Access)}
    (one : Replay emitInstructions base s emitProgram left outS)
    (other : Replay emitInstructions base t emitProgram right outT) (same : SameEmitAddresses s t) : left = right := by
  obtain ⟨firstS, lastS, rfl, bodyS, suffixS⟩ := replay_split (body := emitBody) (suffix := emitSuffix) one
  obtain ⟨firstT, lastT, rfl, bodyT, suffixT⟩ := replay_split (body := emitBody) (suffix := emitSuffix) other
  have sameBody := leaf_fragment_public emitImage bodyS bodyT same emitBody_checked
  have advance (u : CPU) : (execute emitBody u).pc = u.pc + 84#64 := by
    have seq (ops : List Op) (h : ops.all Op.linear = true) (v : CPU) :
        (execute ops v).pc = v.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
      induction ops generalizing v with
      | nil => simp [execute]
      | cons op tail ih =>
        simp only [List.all_cons, Bool.and_eq_true] at h
        change (execute tail (op.step v)).pc = _
        rw [ih h.2, op.linear_pc h.1]
        simp [BitVec.add_assoc, BitVec.ofNat_add]
    simpa [emitBody_length] using seq emitBody emitBody_linear u
  have keepLink : ∀ op ∈ emitBody, op.target ≠ some 1#5 := by
    have all : emitBody.all (fun op => op.target != some 1#5) = true := by decide +kernel
    intro op member
    simpa using List.all_eq_true.mp all op member
  have keepStack : ∀ op ∈ emitBody, op.target ≠ some 2#5 := by
    have all : emitBody.all (fun op => op.target != some 2#5) = true := by decide +kernel
    intro op member
    simpa using List.all_eq_true.mp all op member
  have sameSuffix : SameLeafAddresses suffixImage (execute emitBody s) (execute emitBody t) :=
    ⟨by rw [advance, advance, same.pc],
      (bodyS.keeps_register _ keepLink).trans (same.link.trans (bodyT.keeps_register _ keepLink).symm),
      (bodyS.keeps_register _ keepStack).trans (same.stack.trans (bodyT.keeps_register _ keepStack).symm),
      by simp only [LeafImage.target, suffixImage, zeroReg],
      by simp only [LeafImage.source, suffixImage, zeroReg]⟩
  rw [sameBody, leaf_fragment_public suffixImage suffixS suffixT sameSuffix emitSuffix_checked]

theorem emit_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Replay emitInstructions base s emitProgram events out) (pc : s.pc = base)
    (entry : EmitGrants base s) (loadedCode : loaded emitInstructions base s)
    {scope : Crypto.Baseline.BorrowScope}
    (codeScope : ∀ j < emitSize, scope.protected (base + BitVec.ofNat 64 j))
    (keyScope : ∀ j < 64, scope.protected (emitStatePtr s + BitVec.ofNat 64 j))
    (stateScope : ∀ j < 16, scope.exclusive (emitTagPtr s + BitVec.ofNat 64 j)) :
    ∀ e ∈ events, ∀ a ∈ e, Crypto.Baseline.CallAccess scope (Crypto.RISCV64.memoryEvent a) := by
  obtain ⟨first, last, rfl, body, suffix⟩ := replay_split (body := emitBody) (suffix := emitSuffix) run
  intro e hit a member
  rcases List.mem_append.mp hit with hit | hit
  · exact leaf_accesses emitImage body emitBody_checked (by simpa using pc)
      (fun j hj => codeScope j (emitImage_size ▸ hj)) keyScope stateScope e hit a member
  · obtain ⟨_, _, next, _, _⟩ :=
      leaf_prefix emitImage emitBody_checked emitBody_linear (by simpa using pc) loadedCode entry
    exact leaf_accesses suffixImage suffix emitSuffix_checked (by simpa [emitBody_length] using next)
      (fun j hj => codeScope j (emitImage_size ▸ hj)) (by simp [suffixImage])
      (by simp [suffixImage]) e hit a member

theorem emit_physical_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Replay emitInstructions base s emitProgram events out) (pc : s.pc = base)
    (entry : EmitGrants base s) (loadedCode : loaded emitInstructions base s)
    {scope : Crypto.Baseline.BorrowScope}
    (codeScope : ∀ j < emitSize + 2, scope.protected (base + BitVec.ofNat 64 j))
    (keyScope : ∀ j < 64, scope.protected (emitStatePtr s + BitVec.ofNat 64 j))
    (stateScope : ∀ j < 16, scope.exclusive (emitTagPtr s + BitVec.ofNat 64 j)) :
    ∀ e ∈ events, ∀ a ∈ e, Crypto.Baseline.CallAccess scope (fetchMemoryEvent (fun _ => 4) a) := by
  obtain ⟨first, last, rfl, body, suffix⟩ := replay_split (body := emitBody) (suffix := emitSuffix) run
  have bodyWidths : emitBody.all (fun op => decide (2 ≤ op.width)) = true := by decide +kernel
  have suffixWidths : emitSuffix.all (fun op => decide (2 ≤ op.width)) = true := by decide +kernel
  intro e hit a member
  rcases List.mem_append.mp hit with hit | hit
  · exact leaf_accesses_with_fetch emitImage body emitBody_checked (by simpa using pc) (fun _ => 4) 2
      (fun op present => by
        have h := of_decide_eq_true (List.all_eq_true.mp bodyWidths op present)
        change 4 ≤ op.width + 2
        omega)
      (fun j hj => codeScope j (by simpa only [emitImage_size] using hj)) keyScope stateScope e hit a member
  · obtain ⟨_, _, next, _, _⟩ :=
      leaf_prefix emitImage emitBody_checked emitBody_linear (by simpa using pc) loadedCode entry
    exact leaf_accesses_with_fetch suffixImage suffix emitSuffix_checked
      (by simpa [emitBody_length] using next) (fun _ => 4) 2
      (fun op present => by
        have h := of_decide_eq_true (List.all_eq_true.mp suffixWidths op present)
        change 4 ≤ op.width + 2
        omega)
      (fun j hj => codeScope j (by change j < emitImage.size + 2 at hj; simpa only [emitImage_size] using hj)) (by simp [suffixImage])
      (by simp [suffixImage]) e hit a member

end Crypto.Poly1305.RISCV64
