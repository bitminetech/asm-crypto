import Proofs.AES128CTR.X86Linked

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte ScalarForm)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (execute_live_before)

private def scalarShape : (op : Op) → Option {shape : ScalarForm // op = shape.op}
  | .bswap width dst => some ⟨.bswap width dst, rfl⟩
  | .shift .shl width dst (.imm8 count) => some ⟨.shl width dst count, rfl⟩
  | .rot .ror width dst (.imm8 count) => some ⟨.ror width dst count, rfl⟩
  | .un .dec width dst => some ⟨.count false width dst, rfl⟩
  | op => Crypto.Poly1305.X86_64.scalarShape op

private def operationForm : (i : Instr) → Option (Subtype (fun _ : Unit => CtrLocalForm i))
  | ⟨.call (.rel d), 5⟩ => some ⟨(), .call d rfl⟩
  | ⟨.cmov .b .q .rcx (.reg .r13 false), 4⟩ => some ⟨(), .select rfl⟩
  | ⟨.setcc .ne (.reg .rdx false), 3⟩ => some ⟨(), .lastRound rfl⟩
  | ⟨.un .not .q (.reg r false), 3⟩ => some ⟨(), .complement r rfl⟩
  | i => (scalarShape i.op).map (fun shape => ⟨(), .scalar ⟨shape.val, shape.property⟩⟩)

def operationChecked (i : Instr) : Bool := (operationForm i).isSome

theorem operation_checked {i : Instr} (check : operationChecked i = true) : CtrLocalForm i :=
  let ⟨witness, _⟩ := Option.isSome_iff_exists.mp check
  witness.property

def linear (i : Instr) : Bool :=
  match i.op with
  | .call .. => false
  | _ => Crypto.X86_64.linear i

private theorem linear_scalar (i : Instr) (h : linear i = true) : Crypto.X86_64.linear i = true := by
  unfold linear at h
  split at h
  · contradiction
  · exact h

theorem CtrLocalForm.next_pc {i : Instr} {s : Cpu} (form : CtrLocalForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (straight : linear i = true) : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | scalar known => exact Crypto.X86_64.linear_pc known live after (linear_scalar i straight)
  | call d shape => subst i; contradiction
  | select shape =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip]
  | lastRound shape =>
    subst i
    rw [step_setcc_reg .ne .rdx live]
  | complement r shape =>
    subst i
    rw [step_not_reg .q r live]

def checkFragment (r : CtrRoutine) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (r.decode off = some i ∧ off + i.len ≤ byteLength r.bytes ∧ off < 2 ^ 64) &&
      operationChecked i && (tail.isEmpty || linear i) && checkFragment r (off + i.len) tail

def DataGrants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, ctrAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ DataGrants access tail (step i s)

theorem data_grants_append (access : Authority) (front back : List Instr) (s : Cpu) :
    DataGrants access (front ++ back) s ↔ DataGrants access front s ∧ DataGrants access back (execute front s) := by
  induction front generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i tail ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

def scalarOperations (ops : List Instr) : Bool := ops.all (fun i => (scalarShape i.op).isSome)

theorem DataGrants.of_scalar {access : Authority} {ops : List Instr} {s : Cpu}
    (checked : scalarOperations ops = true) (old : Crypto.Poly1305.X86_64.DataGrants access ops s) :
    DataGrants access ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons i tail ih =>
    simp only [scalarOperations, List.all_cons, Bool.and_eq_true] at checked
    obtain ⟨⟨form, shape⟩, _⟩ := Option.isSome_iff_exists.mp checked.1
    have scalar : Crypto.X86_64.ScalarLeaf i := ⟨form, shape⟩
    obtain ⟨⟨seen, observed, rights⟩, next⟩ := old
    rw [Crypto.Poly1305.X86_64.scalar_accesses scalar] at observed
    exact ⟨⟨seen, (ctr_scalar_accesses scalar).trans observed, rights⟩, ih checked.2 next⟩

def observations : List Instr → Cpu → List Crypto.X86_64.Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (ctrAccesses s i).getD []) :: observations tail (step i s)

theorem observations_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.length_cons, ih]

theorem observations_append (front back : List Instr) (s : Cpu) :
    observations (front ++ back) s = observations front s ++ observations back (execute front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem fragment_observed {r : CtrRoutine} {base : Val} {s : Cpu} {authority : Authority} {off : Nat} {ops : List Instr}
    (checked : checkFragment r off ops = true)
    (pc : s.rip = r.address base + BitVec.ofNat 64 off) (code : CtrCodeLoaded base s)
    (entry : CtrCodeAuthority base authority) (data : DataGrants authority ops s)
    (live : (execute ops s).ms = none) :
    CtrNativeRun base authority s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, straight⟩, rest⟩ := checked
    obtain ⟨⟨accesses, seen, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ authority.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (entry r).code _ (by omega)
    have allowed : PermittedAccesses authority s i accesses := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have form := operation_checked shape
    have fetched := r.fetch_loaded code pc bound decoded
    cases tail with
    | nil =>
      simpa only [observations, seen, Option.getD_some] using
        (CtrNativeRun.step current fetched form seen allowed (.nil _))
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using straight)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have one : CtrNativeRun base authority s [(s.rip, i, accesses)] (step i s) :=
        .step current fetched form seen allowed (.nil _)
      have replay := ih rest nextPC (one.keeps_code entry code) remaining live
      simpa only [observations, seen, Option.getD_some] using
        (CtrNativeRun.step current fetched form seen allowed replay)

theorem fragment_replay {r : CtrRoutine} {base : Val} {s : Cpu} {authority : Authority} {off : Nat} {ops : List Instr}
    (checked : checkFragment r off ops = true)
    (pc : s.rip = r.address base + BitVec.ofNat 64 off) (code : CtrCodeLoaded base s)
    (entry : CtrCodeAuthority base authority) (data : DataGrants authority ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, CtrNativeRun base authority s events (execute ops s) ∧ events.length = ops.length :=
  ⟨observations ops s, fragment_observed checked pc code entry data live, observations_length ops s⟩

end Crypto.AES128CTR.X86_64
