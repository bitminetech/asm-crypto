import Proofs.KzgRootsOfUnity.Qualified.X86Linked
import Proofs.KzgFrPow.X86Fragments
import Proofs.X25519Mul.X86Public

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded localAccesses operationChecked operation_checked
  execute_live_before)


def checkedBranch (i : Instr) : Bool :=
  match i with
  | ⟨.jcc _ _, 2⟩ | ⟨.jmp (.rel _), 2⟩ | ⟨.call (.rel _), 5⟩ => true
  | _ => false

private theorem branch_form {s : Cpu} {i : Instr} {data : List DataAccess}
    (shape : checkedBranch i = true) (seen : localAccesses s i = some data) : RootForm s i data := by
  unfold checkedBranch at shape
  split at shape
  · exact .branch _ _ rfl seen
  · exact .jump _ rfl seen
  · exact .directCall _ rfl seen
  · contradiction

def isPure : Instr → Bool
  | ⟨.bitcnt .bsr .q .rcx (.reg .rbp false), 4⟩ => true
  | ⟨.dshift .shrd .q (.reg destination false) source .cl, 4⟩ => true
  | ⟨.shift .shr .q (.reg .r11 false) .cl, 3⟩ => true
  | ⟨.shift .shl .q (.reg .rdx false) (.imm8 5), 4⟩ => true
  | _ => false

private theorem pure_form {i : Instr} (shape : isPure i = true) : RootPure i := by
  unfold isPure at shape
  split at shape
  · exact .scan
  · exact .window _ _
  · exact .top
  · exact .scale
  · contradiction

def rootAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if isPure i then some [] else localAccesses s i

def DataGrants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ data, rootAccesses s i = some data ∧ ∀ a ∈ data, ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then access.writable p else access.readable p)) ∧
      DataGrants access tail (step i s)

def straightForm (i : Instr) : Bool := isPure i || operationChecked i.op

def straightLine (i : Instr) : Bool := isPure i || (operationChecked i.op && Crypto.X86_64.linear i)

def Wrapper.checkFragment (r : Wrapper) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (r.decode off = some i ∧ off + i.len ≤ byteLength r.bytes ∧ off < 2 ^ 64) &&
      ((tail.isEmpty && (straightForm i || checkedBranch i)) || straightLine i) &&
      r.checkFragment (off + i.len) tail

private theorem straight_form {s : Cpu} {i : Instr} {data : List DataAccess}
    (ok : straightForm i = true) (seen : rootAccesses s i = some data) : RootForm s i data := by
  rcases Bool.or_eq_true_iff.mp ok with pure | ordinary
  · exact .pure (pure_form pure) (Option.some.inj (by simpa [rootAccesses, pure] using seen)).symm
  · by_cases pure : isPure i = true
    · exact .pure (pure_form pure) (Option.some.inj (by simpa [rootAccesses, pure] using seen)).symm
    · exact .localInstruction (operation_checked ordinary) (by simpa [rootAccesses, pure] using seen)

private theorem branch_access {s : Cpu} {i : Instr} {data : List DataAccess}
    (ok : checkedBranch i = true) (seen : rootAccesses s i = some data) : RootForm s i data := by
  have no : isPure i = false := by
    unfold checkedBranch at ok
    split at ok <;> first | rfl | contradiction
  exact branch_form ok (by simpa [rootAccesses, no] using seen)

private theorem linear_shape {i : Instr} (shape : straightLine i = true) : straightForm i = true := by
  rcases Bool.or_eq_true_iff.mp shape with controls | localCode
  · exact Bool.or_eq_true_iff.mpr (.inl controls)
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mp localCode).1)

private theorem pure_pc {i : Instr} {s : Cpu} (form : RootPure i) (live : s.ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | scan =>
    simp (config := {decide := true}) [bsr, X86.step, bitcntEncodable, Cpu.stopped, live, Cpu.readOperand,
      Cpu.getReg, Value.trunc_q, bitScanStep, Cpu.undefBit, Cpu.undefVal, Cpu.setFlags, Cpu.setReg,
      Cpu.setRip, Value.writeView_q, Value.isZero]
    split <;> rfl
  | window d src =>
    have wide : ¬64 < Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) := by
      change ¬64 < (((Value.trunc .b (s.regs.get .rcx)).setWidth 8).toNat % 64)
      omega
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp (config := {decide := true}) [shrd, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Operand.isImm, dshiftEncodable, dshiftMemUndefined, Cpu.readOperand, Cpu.getReg, zero, wide,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView]
  | top =>
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp (config := {decide := true}) [shrTop, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, zero]

  | scale =>
    simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView]

private theorem sequential_pc {i : Instr} {s : Cpu} (shape : straightLine i = true)
    (live : s.ms = none) (next : (step i s).ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp shape with pure | ordinary
  · exact pure_pc (pure_form pure) live
  · obtain ⟨checked, linear⟩ := Bool.and_eq_true_iff.mp ordinary
    exact (operation_checked checked).next_pc live next linear

def publicEvents : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (rootAccesses s i).getD []) :: publicEvents rest (step i s)

theorem publicEvents_append (a b : List Instr) (s : Cpu) :
    publicEvents (a ++ b) s = publicEvents a s ++ publicEvents b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => exact congrArg (List.cons _) (ih (step i s))

theorem publicEvents_regular {ops : List Instr} (regular : ops.all (fun i => !isPure i) = true) (s : Cpu) :
    publicEvents ops s = Crypto.X25519.Mul.X86_64.publicEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at regular
    simp only [publicEvents, Crypto.X25519.Mul.X86_64.publicEvents, rootAccesses, regular.1, if_false]
    exact congrArg (List.cons _) (ih (by simpa using regular.2) (step i s))

theorem observe_linear {Rel : Cpu → Cpu → Prop} {ops : List Instr} {s t : Cpu}
    (initial : Rel s t) (pc : s.rip = t.rip) (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (linear : ops.all straightLine = true)
    (paired : ∀ i ∈ ops, ∀ u v, u.rip = v.rip → u.ms = none → v.ms = none → Rel u v →
      rootAccesses u i = rootAccesses v i ∧ Rel (step i u) (step i v)) :
    publicEvents ops s = publicEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    have shape := List.all_eq_true.mp linear i List.mem_cons_self
    have a := execute_live_before (i :: tail) s liveS
    have b := execute_live_before (i :: tail) t liveT
    have afterA := execute_live_before tail (step i s) liveS
    have afterB := execute_live_before tail (step i t) liveT
    have next := (sequential_pc shape a afterA).trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans
      (sequential_pc shape b afterB).symm)
    obtain ⟨data, states⟩ := paired i List.mem_cons_self s t pc a b initial
    simp only [publicEvents, pc, data]
    exact congrArg (List.cons _) (ih states next liveS liveT
      (List.all_eq_true.mpr (fun p hit => List.all_eq_true.mp linear p (List.mem_cons_of_mem _ hit)))
      (fun p hit => paired p (List.mem_cons_of_mem _ hit)))

theorem pure_observe {ops : List Instr} {s t : Cpu}
    (empty : ∀ i ∈ ops, ∀ u, rootAccesses u i = some []) (linear : ops.all straightLine = true)
    (pc : s.rip = t.rip) (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none) :
    publicEvents ops s = publicEvents ops t := by
  apply observe_linear (Rel := fun _ _ => True) trivial pc liveS liveT linear
  intro i hit u v _ _ _ _
  rw [empty i hit u, empty i hit v]
  exact ⟨rfl, trivial⟩

theorem public_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (· + 1) (ih (step i s))

theorem fragment_replay {base : Val} {access : Authority} {r : Wrapper}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : r.checkFragment off ops = true)
    (pc : s.rip = r.address base + BitVec.ofNat 64 off) (code : loaded r.bytes (r.address base) s)
    (entry : CodeAuthority r.bytes (r.address base) access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay base access s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [Wrapper.checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨decoded, fits, bound⟩, shape⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have fetched : Fetched base s i := .wrapper r (r.fetch_loaded code pc bound decoded)
    cases tail with
    | nil =>
      have last : RootForm s i events := by
        simp only [List.isEmpty_nil, Bool.true_and, Bool.or_eq_true] at shape
        rcases shape with (normal | branch) | seq
        · exact straight_form normal observed
        · exact branch_access branch observed
        · exact straight_form (linear_shape seq) observed
      simpa only [publicEvents, observed, Option.getD_some] using
        (LinkedReplay.step current fetched (.root last) allowed (.nil _))
    | cons j js =>
      have line : straightLine i = true := by simpa using shape
      have form := straight_form (linear_shape line) observed
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := sequential_pc line current nextLive
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have one : LinkedReplay base access s [(s.rip, i, events)] (step i s) :=
        .step current fetched (.root form) allowed (.nil _)
      have replay := ih rest nextPC (one.keeps_code entry code) remaining live
      simpa only [publicEvents, observed, Option.getD_some] using
        (LinkedReplay.step current fetched (.root form) allowed replay)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem fragment_starts :
    Wrapper.roots.checkFragment 0 (enter ++ [bsr] ++ exponentLoads ++ exponentShift ++ exponentStores ++
      prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) = true ∧
    Wrapper.roots.checkFragment 0x65 (preparePower ++ [nearCall x86PowerDelta x86PowerCall]) = true ∧
    Wrapper.roots.checkFragment 0x76 firstWord = true ∧
    Wrapper.roots.checkFragment 0xa4 testIndex = true ∧
    Wrapper.roots.checkFragment 0xa9 (loopArguments ++ [nearCall x86MultiplyDelta x86MultiplyCall]) = true ∧
    Wrapper.roots.checkFragment 0xc1 advanceIndex = true ∧
    Wrapper.roots.checkFragment 0xc7 exit = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
