import Proofs.Poly1305.RISCV64LeafPath

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

def initImage : LeafImage := ⟨initInstructions, 10#5, 11#5, 32, 64, .byte⟩

abbrev keyPtr := initImage.source
abbrev statePtr := initImage.target
abbrev InitGrants := LeafGrants initImage
abbrev SameInitAddresses := SameLeafAddresses initImage

theorem initImage_size : initImage.size = initSize := by decide +kernel

private theorem zeroReg (s : CPU) : s.reg 0#5 = 0#64 := rfl

private def suffixImage : LeafImage := ⟨initInstructions, 0#5, 0#5, 0, 0, .byte⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 33000000 in
private theorem initBody_checked : checkLeafPath initImage 0 initBody = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 33000000 in
private theorem initSuffix_checked : checkLeafPath suffixImage 360 initSuffix = true := by decide +kernel

private theorem initBody_linear : initBody.all Op.linear = true := by decide +kernel
private theorem initBody_length : (initBody.map Op.width).sum = 360 := by decide +kernel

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

theorem init_replay {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded initInstructions base s)
    (entry : InitGrants base s) : ∃ events, Replay initInstructions base s initProgram events (execute initProgram s) := by
  obtain ⟨first, body, next, loadedAfter, retained⟩ :=
    leaf_prefix initImage initBody_checked initBody_linear (by simpa using pc) code entry
  have grants : LeafGrants suffixImage base (execute initBody s) := by
    refine ⟨retained.baseAligned, retained.codeExec, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
  obtain ⟨last, suffix⟩ := leaf_fragment suffixImage initSuffix_checked
    (by simpa [initBody_length] using next) loadedAfter grants
  exact ⟨_, by rw [initProgram, execute_append]; exact replay_join body suffix⟩

set_option maxHeartbeats 3000000 in
theorem init_public_trace {base : Addr} {s t outS outT : CPU} {left right : List (List Access)}
    (one : Replay initInstructions base s initProgram left outS)
    (other : Replay initInstructions base t initProgram right outT) (same : SameInitAddresses s t) : left = right := by
  obtain ⟨firstS, lastS, rfl, bodyS, suffixS⟩ := replay_split (body := initBody) (suffix := initSuffix) one
  obtain ⟨firstT, lastT, rfl, bodyT, suffixT⟩ := replay_split (body := initBody) (suffix := initSuffix) other
  have sameBody := leaf_fragment_public initImage bodyS bodyT same initBody_checked
  have advance (u : CPU) : (execute initBody u).pc = u.pc + 360#64 := by
    have seq (ops : List Op) (h : ops.all Op.linear = true) (v : CPU) :
        (execute ops v).pc = v.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
      induction ops generalizing v with
      | nil => simp [execute]
      | cons op tail ih =>
        simp only [List.all_cons, Bool.and_eq_true] at h
        change (execute tail (op.step v)).pc = _
        rw [ih h.2, op.linear_pc h.1]
        simp [BitVec.add_assoc, BitVec.ofNat_add]
    simpa [initBody_length] using seq initBody initBody_linear u
  have keepLink : ∀ op ∈ initBody, op.target ≠ some 1#5 := by
    have all : initBody.all (fun op => op.target != some 1#5) = true := by decide +kernel
    intro op member
    simpa using List.all_eq_true.mp all op member
  have keepStack : ∀ op ∈ initBody, op.target ≠ some 2#5 := by
    have all : initBody.all (fun op => op.target != some 2#5) = true := by decide +kernel
    intro op member
    simpa using List.all_eq_true.mp all op member
  have sameSuffix : SameLeafAddresses suffixImage (execute initBody s) (execute initBody t) :=
    ⟨by rw [advance, advance, same.pc],
      (bodyS.keeps_register _ keepLink).trans (same.link.trans (bodyT.keeps_register _ keepLink).symm),
      (bodyS.keeps_register _ keepStack).trans (same.stack.trans (bodyT.keeps_register _ keepStack).symm),
      by simp only [LeafImage.target, suffixImage, zeroReg],
      by simp only [LeafImage.source, suffixImage, zeroReg]⟩
  rw [sameBody, leaf_fragment_public suffixImage suffixS suffixT sameSuffix initSuffix_checked]

theorem init_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Replay initInstructions base s initProgram events out) (pc : s.pc = base)
    (entry : InitGrants base s) (loadedCode : loaded initInstructions base s)
    {scope : Crypto.Baseline.BorrowScope}
    (codeScope : ∀ j < initSize, scope.protected (base + BitVec.ofNat 64 j))
    (keyScope : ∀ j < 32, scope.protected (keyPtr s + BitVec.ofNat 64 j))
    (stateScope : ∀ j < 64, scope.exclusive (statePtr s + BitVec.ofNat 64 j)) :
    ∀ e ∈ events, ∀ a ∈ e, Crypto.Baseline.CallAccess scope (Crypto.RISCV64.memoryEvent a) := by
  obtain ⟨first, last, rfl, body, suffix⟩ := replay_split (body := initBody) (suffix := initSuffix) run
  intro e hit a member
  rcases List.mem_append.mp hit with hit | hit
  · exact leaf_accesses initImage body initBody_checked (by simpa using pc)
      (fun j hj => codeScope j (initImage_size ▸ hj)) keyScope stateScope e hit a member
  · obtain ⟨_, _, next, _, _⟩ :=
      leaf_prefix initImage initBody_checked initBody_linear (by simpa using pc) loadedCode entry
    exact leaf_accesses suffixImage suffix initSuffix_checked (by simpa [initBody_length] using next)
      (fun j hj => codeScope j (initImage_size ▸ hj)) (by simp [suffixImage])
      (by simp [suffixImage]) e hit a member

theorem init_physical_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Replay initInstructions base s initProgram events out) (pc : s.pc = base)
    (entry : InitGrants base s) (loadedCode : loaded initInstructions base s)
    {scope : Crypto.Baseline.BorrowScope}
    (codeScope : ∀ j < initSize + 2, scope.protected (base + BitVec.ofNat 64 j))
    (keyScope : ∀ j < 32, scope.protected (keyPtr s + BitVec.ofNat 64 j))
    (stateScope : ∀ j < 64, scope.exclusive (statePtr s + BitVec.ofNat 64 j)) :
    ∀ e ∈ events, ∀ a ∈ e, Crypto.Baseline.CallAccess scope (fetchMemoryEvent (fun _ => 4) a) := by
  obtain ⟨first, last, rfl, body, suffix⟩ := replay_split (body := initBody) (suffix := initSuffix) run
  have bodyWidths : initBody.all (fun op => decide (2 ≤ op.width)) = true := by decide +kernel
  have suffixWidths : initSuffix.all (fun op => decide (2 ≤ op.width)) = true := by decide +kernel
  intro e hit a member
  rcases List.mem_append.mp hit with hit | hit
  · exact leaf_accesses_with_fetch initImage body initBody_checked (by simpa using pc) (fun _ => 4) 2
      (fun op present => by
        have h := of_decide_eq_true (List.all_eq_true.mp bodyWidths op present)
        change 4 ≤ op.width + 2
        omega)
      (fun j hj => codeScope j (by simpa only [initImage_size] using hj)) keyScope stateScope e hit a member
  · obtain ⟨_, _, next, _, _⟩ :=
      leaf_prefix initImage initBody_checked initBody_linear (by simpa using pc) loadedCode entry
    exact leaf_accesses_with_fetch suffixImage suffix initSuffix_checked
      (by simpa [initBody_length] using next) (fun _ => 4) 2
      (fun op present => by
        have h := of_decide_eq_true (List.all_eq_true.mp suffixWidths op present)
        change 4 ≤ op.width + 2
        omega)
      (fun j hj => codeScope j (by change j < initImage.size + 2 at hj; simpa only [initImage_size] using hj)) (by simp [suffixImage])
      (by simp [suffixImage]) e hit a member

end Crypto.Poly1305.RISCV64
