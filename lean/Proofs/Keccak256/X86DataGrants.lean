import Proofs.Keccak256.X86Native

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte AccessForm accessForms operandAccess dataAccesses)
open Crypto.HMACSHA256.X86_64 (localAccesses)

def AllowedData (authority : Authority) (access : DataAccess) : Prop :=
  ∀ p, DataByte access p →
    canonical p = true ∧ if access.write then authority.writable p else authority.readable p

def DataOperandsGranted (authority : Authority) (i : Instr) (cpu : Cpu) : Prop :=
  ∀ data, localAccesses cpu i = some data → ∀ access ∈ data, AllowedData authority access

def ReadWords (authority : Authority) (frame : Val) (n : Nat) : Prop :=
  ∀ i < n, AllowedData authority ⟨false, wordAddress frame i, 8⟩

def WriteWords (authority : Authority) (frame : Val) (n : Nat) : Prop :=
  ∀ i < n, AllowedData authority ⟨true, wordAddress frame i, 8⟩

def place (a : AccessForm) : Bool :=
  decide (a.bytes = 8 ∧ a.ea.index = none ∧ a.ea.ripRel = false ∧ a.ea.seg = none ∧
    ((a.ea.base = some .rsp ∧ a.ea.disp.toNat % 8 = 0 ∧ a.ea.disp.toNat < 400) ∨
     (a.ea.base = some .rsi ∧ a.ea.disp = 0#64 ∧ a.write = false)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem round_access_forms : (roundCode.map fun code => code.all fun i =>
    ((accessForms i).map (fun forms => forms.all place)).getD false).getD false = true := by
  decide +kernel

private theorem place_granted {authority : Authority} {s : Cpu} {form : AccessForm} {frame table : Val}
    (checked : place form = true) (sp : s.regs.get .rsp = frame) (rc : s.regs.get .rsi = table)
    (read : ReadWords authority frame 50) (write : WriteWords authority frame 50)
    (constant : AllowedData authority ⟨false, table, 8⟩) :
    AllowedData authority (form.eval s (s.rip + BitVec.ofNat 64 n)) := by
  obtain ⟨bytes, index, rip, segment, stack | tableAt⟩ := of_decide_eq_true checked
  · obtain ⟨base, aligned, range⟩ := stack
    have disp : BitVec.ofNat 64 (8 * (form.ea.disp.toNat / 8)) = form.ea.disp := by
      rw [show 8 * (form.ea.disp.toNat / 8) = form.ea.disp.toNat by omega]
      simp
    have atWord : form.ea.addr s (s.rip + BitVec.ofNat 64 n) = wordAddress frame (form.ea.disp.toNat / 8) := by
      simp [Ea.addr, Ea.offset, index, rip, segment, base, sp, wordAddress, disp]
    have inside : form.ea.disp.toNat / 8 < 50 := by omega
    cases writable : form.write
    · simpa only [AccessForm.eval, writable, atWord, bytes] using read _ inside
    · simpa only [AccessForm.eval, writable, atWord, bytes] using write _ inside
  · obtain ⟨base, offset, writable⟩ := tableAt
    simpa [AccessForm.eval, Ea.addr, Ea.offset, index, rip, segment, base, rc, offset,
      writable, bytes] using constant

theorem round_observation {i : Instr} {command : Assignment} (known : roundInstruction i = some command)
    (s : Cpu) : localAccesses s i =
      (accessForms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))) := by
  rcases i with ⟨op, len⟩
  have operand (nr : Val) (write : Bool) (width : Size) (value : Operand) :
      (Crypto.X86_64.form write width value).map (AccessForm.eval s nr) = operandAccess s nr write width value := by
    cases value <;> rfl
  cases op <;> try (simp [roundInstruction, guard] at known; done)
  all_goals try cases ‹Size› <;> try (simp [roundInstruction, guard] at known; done)
  all_goals try cases ‹BinKind› <;> try (simp [roundInstruction, guard] at known; done)
  all_goals try cases ‹UnKind› <;> try (simp [roundInstruction, guard] at known; done)
  all_goals try cases ‹RotKind› <;> try (simp [roundInstruction, guard] at known; done)
  all_goals try cases ‹ShiftAmt› <;> try (simp [roundInstruction, guard] at known; done)
  all_goals
    simp only [localAccesses, dataAccesses, accessForms, Instr.op, Instr.len,
      Option.map_some, List.map_append, operand]

theorem place_public {s t : Cpu} {form : AccessForm} (checked : place form = true)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (table : s.regs.get .rsi = t.regs.get .rsi)
    (nextS nextT : Val) : form.eval s nextS = form.eval t nextT := by
  obtain ⟨_, index, rip, segment, bases⟩ := of_decide_eq_true checked
  rcases bases with ⟨stack, _, _⟩ | ⟨constant, _, _⟩
  · simp [AccessForm.eval, Ea.addr, Ea.offset, index, rip, segment, stack, sp]
  · simp [AccessForm.eval, Ea.addr, Ea.offset, index, rip, segment, constant, table]

private theorem round_step_granted {authority : Authority} {i : Instr} {command : Assignment}
    {s : Cpu} {frame table timer : Val} {rc : UInt64}
    (known : roundInstruction i = some command) (entry : RoundEntry s frame table timer rc)
    (accesses : ((accessForms i).map (fun forms => forms.all place)).getD false = true)
    (read : ReadWords authority frame 50) (write : WriteWords authority frame 50)
    (constant : AllowedData authority ⟨false, table, 8⟩) :
    DataOperandsGranted authority i s := by
  intro data eq access hit
  rw [round_observation known s] at eq
  cases form : accessForms i with
  | none => simp [form] at accesses
  | some forms =>
    rw [form] at eq accesses
    have values : forms.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len)) = data := Option.some.inj eq
    subst data
    obtain ⟨value, listed, rfl⟩ := List.mem_map.mp hit
    exact place_granted (List.all_eq_true.mp accesses value listed) entry.stack entry.table read write constant

set_option maxRecDepth 8192 in
theorem round_grants {authority : Authority} {code : List Instr} {commands : List Assignment}
    (decoded : code.mapM roundInstruction = some commands)
    (flags : commands.all preservesPointers = true)
    (forms : code.all (fun i => ((accessForms i).map (fun forms => forms.all place)).getD false) = true)
    {cpu : Cpu} {frame table timer : Val} {rc : UInt64} (entry : RoundEntry cpu frame table timer rc)
    (read : ReadWords authority frame 50) (write : WriteWords authority frame 50)
    (constant : AllowedData authority ⟨false, table, 8⟩) : DataGranted authority code cpu := by
  induction code generalizing commands cpu with
  | nil => trivial
  | cons i tail ih =>
    cases head : roundInstruction i with
    | none => simp [List.mapM_cons, head] at decoded
    | some command =>
      cases rest : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, head, rest] at decoded
      | some commandsTail =>
        have same : command :: commandsTail = commands := by
          simpa [List.mapM_cons, head, rest, pure] using decoded
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at flags forms
        exact ⟨round_step_granted head entry forms.1 read write constant,
          ih rest flags.2 forms.2 (entry.next head flags.1).1⟩

end Crypto.Keccak256.X86_64
