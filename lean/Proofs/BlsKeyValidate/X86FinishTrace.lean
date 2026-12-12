import Proofs.BlsKeyValidate.X86Publish
import Proofs.BlsKeyValidatePoint.X86Return

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace Crypto.BlsKeyValidate.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreEvents restoreSlot
  rangeEvents releaseFrame release_step pop_step)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)

theorem publish_trace (s : Cpu) (live : s.ms = none) :
    observations publish s = [(s.rip,compareStatus,[]), (s.rip+4#64,setStatus,[]),
      (s.rip+7#64,widenStatus,[]), (s.rip+10#64,storeFlag,[⟨true,s.regs.get .rbp,8⟩]),
      (s.rip+14#64,clearStatus,[])] := by
  let a := step compareStatus s
  have haEq : a = _ := step_cmp_reg_imm .q .rax _ live
  have ha : a.ms = none := by rw [haEq]; exact live
  let b := step setStatus a
  have hbEq : b = _ := step_setcc_reg .e .rax ha
  have hb : b.ms = none := by rw [hbEq]; exact ha
  let c := step widenStatus b
  have hcEq : c = _ := step_movx .zero .d .b .rax .rax hb
  have hc : c.ms = none := by rw [hcEq]; exact hb
  let d := step storeFlag c
  have hdEq : d = _ := step_mov_mem_reg .q (fromReg .rbp 0) .rax hc rfl
  change (s.rip,compareStatus,_) :: (a.rip,setStatus,_) :: (b.rip,widenStatus,_) ::
    (c.rip,storeFlag,_) :: (d.rip,clearStatus,_) :: [] = _
  rw [hdEq, hcEq, hbEq, haEq]
  simp [compareStatus, setStatus, widenStatus, storeFlag, clearStatus, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.offset, Ea.addr, BitVec.add_assoc]
  change c.regs.get .rbp = _
  rw [hcEq, hbEq, haEq]
  rfl

private theorem observation_range (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

private theorem pops_trace (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    rangeEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (restoreSlot s item) live (fun p h => fixed p (List.mem_cons_of_mem _ h))
    have sp : (restoreSlot s item).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ kept, Regs.get_set_same]
    change (_, _, _) :: rangeEvents (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (step (popInstruction item) s) = _
    rw [pop_step _ _ live, following, sp]
    rfl

theorem leave_trace (s : Cpu) (live : s.ms = none) :
    observations (returnCode 152#64 7) s =
      (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩, []) ::
      restoreEvents (s.rip + 7#64) (s.regs.get .rsp + 152#64) returnSlots := by
  have agrees : ∀ i ∈ returnCode 152#64 7, ∀ t,
      Crypto.BlsFpNeg.X86_64.localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i found t
    simp only [returnCode, returnSlots, List.map, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have fixed : ∀ item ∈ returnSlots, item.1 ≠ .rsp := by
    intro item member
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst item <;> decide
  rw [observation_range _ _ agrees]
  let next := releaseFrame s 152#64 7
  have later := pops_trace returnSlots next live fixed
  have released : step ⟨.bin .add .q (.reg .rsp) (.imm 152#64), 7⟩ s = next :=
    release_step s 152#64 7 live
  change _ :: rangeEvents _ (step ⟨.bin .add .q (.reg .rsp) (.imm 152#64), 7⟩ s) = _
  rw [released]
  change _ :: rangeEvents (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) next = _
  rw [later]
  simp [next, releaseFrame, Regs.get_set_same, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem append_observations (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, observations, execute, ih, List.foldl_cons]

theorem finish_trace (s : Cpu) (live : s.ms = none) :
    observations finish s = [(s.rip,compareStatus,[]), (s.rip+4#64,setStatus,[]),
      (s.rip+7#64,widenStatus,[]), (s.rip+10#64,storeFlag,[⟨true,s.regs.get .rbp,8⟩]),
      (s.rip+14#64,clearStatus,[]),
      (s.rip+19#64,⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩,[])] ++
      restoreEvents (s.rip+19#64+7#64) (s.regs.get .rsp+152#64) returnSlots := by
  have pub := publish_effect s live
  rw [finish, append_observations, publish_trace s live, ← show publishState s = execute publish s from rfl,
    leave_trace (publishState s) pub.live, pub.pc, pub.stack]
  rfl

theorem pop_access (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
    (seen : e ∈ restoreEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i ≤ slots.length, a = ⟨false, sp + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction slots generalizing pc sp with
  | nil =>
    obtain rfl := List.mem_singleton.mp seen
    obtain rfl := List.mem_singleton.mp belongs
    exact ⟨0, by simp, by simp⟩
  | cons item tail ih =>
    rw [restoreEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, fits, whereAt⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [whereAt, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]

open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority wrapper_form)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.Keccak256 (byteLength)

def checkSuffix (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
      decide (decodeAt decodeChunk (bytes adx) off = some i ∧ off + i.len ≤ byteLength (bytes adx) ∧ off < 2 ^ 64) &&
        (decide (i = setStatus) || (Crypto.Poly1305.X86_64.scalarShape i.op).isSome) &&
        (tail.isEmpty || Crypto.X86_64.linear i) && checkSuffix adx (off + i.len) tail

theorem suffix_checked (adx : Bool) : checkSuffix adx 29 finish = true := by
  cases adx <;> decide +kernel

private theorem live_before (ops : List Instr) (s : Cpu) (done : (execute ops s).ms = none) : s.ms = none := by
  induction ops generalizing s with
  | nil => exact done
  | cons i tail ih =>
    have active := ih (step i s) done
    cases fault : s.ms with
    | none => rfl
    | some _ => simp [step, Cpu.stopped, fault] at active

theorem retire_fragment {adx : Bool} {base : Val} {rights : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkSuffix adx off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded (bytes adx) base s) (entry : CodeAuthority (bytes adx) base rights)
    (allowed : ∀ e ∈ observations ops s, ∀ access ∈ e.2.2, ∀ p, DataByte access p →
      canonical p = true ∧ (if access.write then rights.writable p else rights.readable p))
    (done : (execute ops s).ms = none) :
    LinkedReplay (family adx base) rights s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkSuffix, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at check
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := check
    have live := live_before (i :: tail) s done
    have fetched := fetch_loaded image pc fit parsed
    let data := (BlsFpNeg.X86_64.localAccesses s i).getD []
    have head : (s.rip, i, data) ∈ observations (i :: tail) s := List.mem_cons_self
    have grants : PermittedAccesses rights s i data := by
      refine ⟨?_, allowed _ head⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have getForm : (wrapperFamily adx base).form () i ∧ wrapperObserve s i = some data ∧
        (Crypto.X86_64.linear i = true → (step i s).ms = none →
          (step i s).rip = s.rip + BitVec.ofNat 64 i.len) := by
      rcases supported with atSet | regular
      · subst i
        refine ⟨.inr rfl, by simp [wrapperObserve]; rfl, fun _ _ => ?_⟩
        rw [setStatus, step_setcc_reg .e .rax live]
      · have kind := wrapper_form regular
        have someAccess : (BlsFpNeg.X86_64.localAccesses s i).isSome = true := by
          cases kind with
          | scalar scalar =>
            obtain ⟨form, same⟩ := scalar
            rcases i with ⟨op, width⟩
            change op = form.op at same
            subst op
            cases form
            case count => rename_i increment width operand; cases increment <;> rfl
            all_goals rfl
          | negate same => subst i; rfl
        obtain ⟨seen, observes⟩ := Option.isSome_iff_exists.mp someAccess
        exact ⟨.inl (.localInstruction kind),
          by dsimp [data]; rw [observes]; exact wrapper_observe_some observes,
          fun straight active => kind.next_pc live active straight⟩
    obtain ⟨kind, observed, nextPC⟩ := getForm
    have one : LinkedReplay (family adx base) rights s [(s.rip, i, data)] (step i s) :=
      (LinkedReplay.step (family := wrapperFamily adx base) (r := ()) live fetched kind observed grants (.nil _)).sumLeft _
    cases tail with
    | nil => exact one
    | cons next last =>
      have nextLive := live_before (next :: last) (step i s) done
      have loc := nextPC (by simpa using linear) nextLive
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at loc
      exact one.append (ih rest loc (one.keeps_code ⟨entry.code, entry.separate⟩ image)
        (fun e he => allowed e (List.mem_cons_of_mem _ he)) done)

theorem suffix_data (s : Cpu) (live : s.ms = none) (rights : Authority)
    (write : ∀ p, DataByte ⟨true, s.regs.get .rbp, 8⟩ p → canonical p = true ∧ rights.writable p)
    (read : ∀ i ≤ 6, ∀ p, DataByte ⟨false, s.regs.get .rsp + 152#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rights.readable p) :
    ∀ e ∈ observations finish s, ∀ a ∈ e.2.2, ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then rights.writable p else rights.readable p) := by
  intro e he a ha p hit
  rw [finish_trace s live] at he
  rcases List.mem_append.mp he with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_singleton, List.not_mem_nil] at ha
    subst a
    exact write p hit
  · obtain ⟨i, fits, rfl⟩ := pop_access returnSlots _ _ tail ha
    change i ≤ 6 at fits
    exact read i fits p hit

end Crypto.BlsKeyValidate.X86_64
