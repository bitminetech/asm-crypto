import Proofs.Ed25519ScalarReduce.X86PublicProducts
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode snapshotWords_tracePublic)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode returnSlots releaseFrame release_step xor_accumulator)
open Crypto.Poly1305.X86_64 (step_mov callerEnter execute_append)
open Crypto.Kzg.FrMul.X86_64 (dataAccesses pushInstruction push_observe restore_observe)
open Crypto.X86_64.LocalReplay (observe observe_append)

private def Silent (i : Instr) : Prop :=
  (∀ s, dataAccesses s i = some []) ∧
    ∀ s, s.ms = none → (step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧ (step i s).ms = none

private theorem silent_move (dst src : GPR) : Silent (move dst src) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro s live
  unfold move
  rw [step_mov _ (.reg dst) (.reg src) _ live rfl rfl]
  exact ⟨rfl, live⟩

private theorem silent_lea (dst : GPR) (a : Ea) (len : Nat) (unlocked : a.lock = false) : Silent ⟨.lea .q dst a, len⟩ := by
  refine ⟨fun _ => rfl, ?_⟩
  intro s live
  rw [step_lea .q _ _ live unlocked]
  exact ⟨rfl, live⟩

private theorem silent_addr (dst src : GPR) (off : Val) (len : Nat) : Silent (addr dst src off len) :=
  silent_lea dst _ len rfl

private theorem silent_trace (ops : List Instr) (silent : ∀ i ∈ ops, Silent i) {s t : Cpu}
    (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) : observe ops s = observe ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i rest ih =>
    have head := silent i List.mem_cons_self
    have fronts := congrArg (fun p : Val => (p, i, ([] : List Crypto.ARM64.Imported.DataAccess))) pc
    have tails := ih (fun j h => silent j (List.mem_cons_of_mem _ h))
      ((head.2 s liveS).1.trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans ((head.2 t liveT).1).symm))
      (head.2 s liveS).2 (head.2 t liveT).2
    simpa only [Crypto.Kzg.FrMul.X86_64.observe, head.1 s, head.1 t, Option.getD_some] using
      congrArg₂ List.cons fronts tails

private theorem capture_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    observe capturePointers s = observe capturePointers t := by
  refine silent_trace capturePointers ?_ pc liveS liveT
  intro i present
  simp only [capturePointers, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact silent_move _ _
  · exact silent_lea _ _ _ rfl

theorem lower_arguments_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    observe mulLowerArgs s = observe mulLowerArgs t := by
  refine silent_trace mulLowerArgs ?_ pc liveS liveT
  intro i present
  simp only [mulLowerArgs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact silent_move .rdi .rsp
  · exact silent_addr .rsi .rbp 72 4
  · exact silent_move .rdx .rbp
  · exact silent_addr .rcx .rsp 64 5

theorem upper_arguments_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    observe mulUpperArgs s = observe mulUpperArgs t := by
  refine silent_trace mulUpperArgs ?_ pc liveS liveT
  intro i present
  simp only [mulUpperArgs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact silent_addr .rdi .rsp 32 5
  · exact silent_addr .rsi .rbp 104 4
  · exact silent_move .rdx .rbp
  · exact silent_addr .rcx .rsp 96 5

theorem sum_arguments_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    observe addArgs s = observe addArgs t := by
  refine silent_trace addArgs ?_ pc liveS liveT
  intro i present
  simp only [addArgs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact silent_move .rdi .rsp
  · exact silent_addr .rsi .rsp 64 5
  · exact silent_addr .rdx .rsp 96 5
  · exact silent_move .rcx .rbp

theorem final_pointers_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    observe finalPointers s = observe finalPointers t := by
  refine silent_trace finalPointers ?_ pc liveS liveT
  intro i present
  simp only [finalPointers, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact silent_move .rdi .rsp
  · exact silent_addr .rsi .rsp 32 5
  · exact silent_move .rdx .rbp
  · exact silent_move .rcx .rbx

private theorem reserve_public {s t : Cpu} (pc : s.rip = t.rip) (rsp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observe (callerEnter 136 7) s = observe (callerEnter 136 7) t := by
  let pushes := saveSlots.map pushInstruction
  let adjust : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩
  have position (u : Cpu) (live : u.ms = none) : (execute pushes u).rip = u.rip + 10#64 := by
    change (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  have tail : observe [adjust] (execute pushes s) = observe [adjust] (execute pushes t) := by
    change [((execute pushes s).rip, adjust, [])] = [((execute pushes t).rip, adjust, [])]
    rw [position s liveS, position t liveT, pc]
  change observe (pushes ++ [adjust]) s = observe (pushes ++ [adjust]) t
  rw [observe_append, observe_append]
  exact congrArg₂ List.append (push_observe saveSlots liveS liveT pc rsp) tail

private theorem observe_snapshots_eq (ops : List Instr) (s : Cpu)
    (allowed : ∀ i ∈ ops, ∀ u, dataAccesses u i = Crypto.BlsFpNeg.X86_64.localAccesses u i) :
    observe ops s = observeScalarCode ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [Crypto.Kzg.FrMul.X86_64.observe, observeScalarCode, allowed i List.mem_cons_self s,
      ih (step i s) (fun j h => allowed j (List.mem_cons_of_mem _ h))]

private theorem snapshot_observation_agrees (s : Cpu) : observe snapshots s = observeScalarCode snapshots s := by
  apply observe_snapshots_eq
  intro i present u
  unfold snapshots at present
  obtain ⟨j, member, fromWord⟩ := List.mem_flatMap.mp present
  simp only [copyWord, List.mem_cons, List.not_mem_nil, or_false] at fromWord
  rcases fromWord with rfl | rfl <;> rfl

theorem prefix_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    observe (setup ++ mulLowerArgs) a.cpu = observe (setup ++ mulLowerArgs) b.cpu := by
  have initial := a.entry.trans b.entry.symm
  have front := reserve_public initial same.stack a.live b.live
  have fa := Crypto.Poly1305.X86_64.entered_caller_state a.cpu 136 7
  have fb := Crypto.Poly1305.X86_64.entered_caller_state b.cpu 136 7
  have fpc : (framed a.cpu).rip = (framed b.cpu).rip :=
    fa.2.1.trans ((congrArg (· + (10#64 + BitVec.ofNat 64 7)) initial).trans fb.2.1.symm)
  have middle := capture_public fpc (fa.1.trans a.live) (fb.1.trans b.live)
  have aa := captured_fields base a.cpu a.live a.entry
  have bb := captured_fields base b.cpu b.live b.entry
  have copies := snapshotWords_tracePublic .rdi 0 (by decide) (aa.cursor.trans bb.cursor.symm)
    (aa.stack.trans (same.snapshot.trans bb.stack.symm)) (aa.input.trans (same.input.trans bb.input.symm))
    aa.alive bb.alive 8
  rw [← same_snapshot_instructions] at copies
  have copyTrace : observe snapshots (captured a.cpu) = observe snapshots (captured b.cpu) := by
    rw [snapshot_observation_agrees, snapshot_observation_agrees]
    exact copies.1
  have finish := lower_arguments_public copies.2.1 copies.2.2.2.2.2.2.2.2.1 copies.2.2.2.2.2.2.2.2.2
  have startTrace : observe setup a.cpu = observe setup b.cpu := by
    rw [setup_shape, observe_append, observe_append, observe_append, observe_append]
    rw [capture_prefix a.cpu a.live, capture_prefix b.cpu b.live, copyTrace, front]
    have enterA : execute (callerEnter 136 7) a.cpu = framed a.cpu :=
      Crypto.Poly1305.X86_64.caller_enter_execution _ _ _ a.live
    have enterB : execute (callerEnter 136 7) b.cpu = framed b.cpu :=
      Crypto.Poly1305.X86_64.caller_enter_execution _ _ _ b.live
    rw [enterA, enterB, middle]
  rw [observe_append, observe_append, startTrace, exact_setup_effect a.cpu a.live, exact_setup_effect b.cpu b.live]
  exact congrArg (List.append _) finish

end Crypto.Ed25519.ScalarReduce.X86_64
