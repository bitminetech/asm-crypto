import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access InRegion Width memoryEvent)
open Crypto.Baseline
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure LeafImage where
  instructions : List (Array UInt8)
  sourceReg : Reg
  targetReg : Reg
  sourceBytes : Nat
  targetBytes : Nat
  sourceWidth : Width

def LeafImage.source (r : LeafImage) (s : CPU) : Addr := s.reg r.sourceReg
def LeafImage.target (r : LeafImage) (s : CPU) : Addr := s.reg r.targetReg
def LeafImage.size (r : LeafImage) : Nat := byteLength r.instructions

variable (routine : LeafImage)

structure LeafGrants (base : Addr) (s : CPU) : Prop where
  baseAligned : base.toNat % 2 = 0
  codeExec : s.mem.canExec base routine.size = true
  sourceRead : s.mem.canRead (routine.source s) routine.sourceBytes = true
  sourceAligned : (routine.source s).toNat % routine.sourceWidth.bytes = 0
  targetAligned : (routine.target s).toNat % 8 = 0
  targetWrite : s.mem.canWrite (routine.target s) routine.targetBytes = true

private def visible : List Reg := [1#5, 2#5, routine.sourceReg, routine.targetReg]

private def quiet (op : Op) : Bool := !(visible routine).any (fun r => op.target == some r)

private theorem quiet_reg (op : Op) (s : CPU) (quietOp : quiet routine op = true) (r : Reg) (inList : r ∈ visible routine) :
    (op.step s).reg r = s.reg r := by
  apply op.keeps_register s
  intro changes
  have found : (visible routine).any (fun r => op.target == some r) = true :=
    List.any_eq_true.mpr ⟨r, inList, by simp [changes]⟩
  simp [quiet, found] at quietOp

private theorem after_grants {base : Addr} {s : CPU} {op : Op}
    (before : LeafGrants routine base s) (quietOp : quiet routine op = true) : LeafGrants routine base (op.step s) := by
  have k : routine.source (op.step s) = routine.source s := quiet_reg routine op s quietOp _ (by simp [visible])
  have p : routine.target (op.step s) = routine.target s := quiet_reg routine op s quietOp _ (by simp [visible])
  have exec := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base routine.size
  refine ⟨before.baseAligned, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Arm64.Memory.canExec, exec] using before.codeExec
  · rw [k]
    exact (op.memory_grants s (routine.source s) routine.sourceBytes).2 before.sourceRead
  · rw [k]
    exact before.sourceAligned
  · rw [p]
    exact before.targetAligned
  · rw [p, (op.memory_grants s (routine.target s) routine.targetBytes).1]
    exact before.targetWrite

private def memoryFits : Op → Bool
  | .core (.core (.scalar ⟨.load width _ r off, _⟩)) =>
    decide (r = routine.sourceReg ∧ width = routine.sourceWidth ∧
      off.toNat + width.bytes ≤ routine.sourceBytes ∧ off.toNat % width.bytes = 0)
  | .core (.core (.scalar ⟨.store width _ r off, _⟩)) =>
    decide (r = routine.targetReg ∧ width = .double ∧ off.toNat + 8 ≤ routine.targetBytes ∧ off.toNat % 8 = 0)
  | _ => true

private theorem fetch_granted {base : Addr} {s : CPU} (entry : LeafGrants routine base s) (off width : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 off) (even : off % 2 = 0) (fits : off + width ≤ routine.size) :
    (Access.fetch s.pc width).permitted s.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := entry.baseAligned
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp entry.codeExec _ (by omega)

private theorem data_granted {base : Addr} {s : CPU} (entry : LeafGrants routine base s) (op : Op)
    (fits : memoryFits routine op = true) (executable : (Access.fetch s.pc op.width).permitted s.mem = true) :
    (op.accesses s).all (Access.permitted s.mem) = true := by
  cases op with
  | core op =>
    cases op with
    | core inner =>
      cases inner with
      | scalar ins =>
        obtain ⟨work, n⟩ := ins
        cases work <;> try simpa [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
          Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses] using executable
        case load w r ptr off =>
          simp only [memoryFits, decide_eq_true_eq] at fits
          obtain ⟨rfl, rfl, limit, aligned⟩ := fits
          have within : InRegion (routine.source s) routine.sourceBytes (routine.source s + off) routine.sourceWidth :=
            ⟨off.toNat, limit, aligned, by simp⟩
          have read := within.permitted_read entry.sourceAligned entry.sourceRead
          simpa [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
            Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, executable, read, LeafImage.source] using
            And.intro executable read
        case store w r ptr off =>
          simp only [memoryFits, decide_eq_true_eq] at fits
          obtain ⟨rfl, rfl, limit, aligned⟩ := fits
          have within : InRegion (routine.target s) routine.targetBytes (routine.target s + off) .double :=
            ⟨off.toNat, limit, aligned, by simp⟩
          have write := within.permitted_write entry.targetAligned entry.targetWrite
          simpa [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
            Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, executable, write, LeafImage.target] using
            And.intro executable write
      | sub | lui | jal => simpa [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width] using executable
    | addImmediateWord => simpa [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.ChaCha20.RISCV64.Op.width] using executable
  | mul | sltu => simpa [Op.accesses] using executable

def checkLeafPath : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt routine.instructions off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ routine.size ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && memoryFits routine op && quiet routine op && checkLeafPath (off + op.width) tail

private theorem keeps_leaf_image {base : Addr} {s : CPU} (op : Op)
    (code : loaded routine.instructions base s) (grants : LeafGrants routine base s)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) : loaded routine.instructions base (op.step s) := by
  intro i hi
  have inside : i < routine.size := hi
  have noWrite : ((s.mem.perm (base + BitVec.ofNat 64 i)).w && !(s.mem.perm (base + BitVec.ofNat 64 i)).x) = false := by
    have execute := (allPerm_true_iff _ _ _ _).mp grants.codeExec i inside
    simp [execute]
  change UInt8.ofBitVec ((op.step s).mem.read8 (base + BitVec.ofNat 64 i)) = _
  rw [read8_of_cell _ (op.protected_cell s _ allowed noWrite)]
  exact code i hi

theorem leaf_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkLeafPath routine off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : loaded routine.instructions base s) (entry : LeafGrants routine base s) :
    ∃ events, Replay routine.instructions base s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons op tail ih =>
    simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨parsed, even, fit, bound⟩, linear⟩, memory⟩, stable⟩, rest⟩ := checked
    have accessed := data_granted routine entry op memory (fetch_granted routine entry off op.width pc even fit)
    have fetched := fetch_loaded code pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step fetched accessed (.nil _)⟩
    | cons later restOps =>
      have next := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at next
      obtain ⟨events, after⟩ := ih rest next (keeps_leaf_image routine op code entry accessed) (after_grants routine entry stable)
      exact ⟨_, .step fetched accessed after⟩

/-- Run a linear checked prefix and retain its image and argument grants at the next PC. -/
theorem leaf_prefix {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkLeafPath routine off ops = true) (linear : ops.all Op.linear = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : loaded routine.instructions base s) (entry : LeafGrants routine base s) :
    ∃ events, Replay routine.instructions base s ops events (execute ops s) ∧
      (execute ops s).pc = base + BitVec.ofNat 64 (off + (ops.map Op.width).sum) ∧
      loaded routine.instructions base (execute ops s) ∧ LeafGrants routine base (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil s, by simpa [execute] using pc, code, entry⟩
  | cons op tail ih =>
    simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨parsed, even, fit, bound⟩, _⟩, memory⟩, stable⟩, rest⟩ := checked
    have accessed := data_granted routine entry op memory (fetch_granted routine entry off op.width pc even fit)
    have fetched := fetch_loaded code pc bound parsed
    have lin := List.all_eq_true.mp linear op List.mem_cons_self
    have next := op.linear_pc lin s
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at next
    obtain ⟨events, after, nextPc, maintained, grants⟩ := ih rest
      (List.all_eq_true.mpr fun i member => List.all_eq_true.mp linear i (List.mem_cons_of_mem _ member))
      next (keeps_leaf_image routine op code entry accessed) (after_grants routine entry stable)
    exact ⟨_, .step fetched accessed after, by simpa [execute, Nat.add_assoc] using nextPc, maintained, grants⟩

private theorem access_class (op : Op) {s : CPU}
    (fits : memoryFits routine op = true) {a : Access} (hit : a ∈ op.accesses s) :
    a = .fetch s.pc op.width ∨
    (∃ (off : Addr) (width : Width), off.toNat + width.bytes ≤ routine.sourceBytes ∧
      a = .read (routine.source s + off) width) ∨
    (∃ off : Addr, off.toNat + 8 ≤ routine.targetBytes ∧ a = .write (routine.target s + off) .double) := by
  cases op with
  | core chacha =>
    cases chacha with
    | core hmac =>
      cases hmac with
      | scalar ins =>
        obtain ⟨work, n⟩ := ins
        cases work <;> try
          exact .inl (List.mem_singleton.mp hit)
        case load width dst ptr off =>
          obtain ⟨rfl, rfl, room, _⟩ := of_decide_eq_true fits
          rcases List.mem_cons.mp hit with hit | hit
          · exact .inl hit
          · exact .inr (.inl ⟨off, routine.sourceWidth, room, List.mem_singleton.mp hit⟩)
        case store width src ptr off =>
          obtain ⟨rfl, rfl, room, _⟩ := of_decide_eq_true fits
          rcases List.mem_cons.mp hit with hit | hit
          · exact .inl hit
          · exact .inr (.inr ⟨off, room, List.mem_singleton.mp hit⟩)
      | sub | lui | jal => exact .inl (List.mem_singleton.mp hit)
    | addImmediateWord => exact .inl (List.mem_singleton.mp hit)
  | mul | sltu => exact .inl (List.mem_singleton.mp hit)

def fetchMemoryEvent (width : Nat → Nat) : Access → Crypto.Baseline.AccessEvent
  | .fetch address n => memoryEvent (.fetch address (width n))
  | access => memoryEvent access

theorem leaf_accesses_with_fetch {base : Addr} {s out : CPU} {code : List Op} {events : List (List Access)}
    (replay : Replay routine.instructions base s code events out) {scope : BorrowScope} {off : Nat}
    (checked : checkLeafPath routine off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fetchWidth : Nat → Nat) (extra : Nat)
    (fetchKnown : ∀ op ∈ code, fetchWidth op.width ≤ op.width + extra)
    (codeScope : ∀ j < routine.size + extra, scope.protected (base + BitVec.ofNat 64 j))
    (sourceScope : ∀ j < routine.sourceBytes, scope.protected (routine.source s + BitVec.ofNat 64 j))
    (targetScope : ∀ j < routine.targetBytes, scope.exclusive (routine.target s + BitVec.ofNat 64 j)) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (fetchMemoryEvent fetchWidth a) := by
  induction replay generalizing off with
  | nil => simp
  | @step s out op tail events _ _ _ ih =>
    simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨_, _, room, _⟩, linear⟩, fits⟩, quietOp⟩, remaining⟩ := checked
    intro e hit a member
    rcases List.mem_cons.mp hit with rfl | later
    · rcases access_class routine op fits member with rfl | ⟨k, w, bound, rfl⟩ | ⟨k, bound, rfl⟩
      · refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
        rintro p ⟨j, hj, rfl⟩
        change j < fetchWidth op.width at hj
        have width := fetchKnown op List.mem_cons_self
        change scope.protected (s.pc + BitVec.ofNat 64 j)
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact codeScope _ (by omega)
      · refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
        rintro p ⟨j, hj, rfl⟩
        change j < w.bytes at hj
        change scope.protected (routine.source s + k + BitVec.ofNat 64 j)
        rw [show k = BitVec.ofNat 64 k.toNat from by simp, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact sourceScope _ (by omega)
      · refine ⟨fun _ h => h.elim, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
        rintro p ⟨j, hj, rfl⟩
        change j < 8 at hj
        change scope.exclusive (routine.target s + k + BitVec.ofNat 64 j)
        rw [show k = BitVec.ofNat 64 k.toNat from by simp, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact targetScope _ (by omega)
    · cases tail with
      | nil =>
        cases ‹Replay routine.instructions base (op.step s) [] events out›
        simp at later
      | cons next tail =>
        have moved := op.linear_pc (by simpa using linear) s
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
        have source : routine.source (op.step s) = routine.source s :=
          quiet_reg routine op s quietOp _ (by simp [visible])
        have target : routine.target (op.step s) = routine.target s :=
          quiet_reg routine op s quietOp _ (by simp [visible])
        exact ih remaining moved (fun instruction occurs => fetchKnown instruction (List.mem_cons_of_mem _ occurs)) (by rw [source]; exact sourceScope)
          (by rw [target]; exact targetScope) e later a member

theorem leaf_accesses {base : Addr} {s out : CPU} {code : List Op} {events : List (List Access)}
    (replay : Replay routine.instructions base s code events out) {scope : BorrowScope} {off : Nat}
    (checked : checkLeafPath routine off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (codeScope : ∀ j < routine.size, scope.protected (base + BitVec.ofNat 64 j))
    (sourceScope : ∀ j < routine.sourceBytes, scope.protected (routine.source s + BitVec.ofNat 64 j))
    (targetScope : ∀ j < routine.targetBytes, scope.exclusive (routine.target s + BitVec.ofNat 64 j)) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  intro e he a ha
  have covered := leaf_accesses_with_fetch routine replay checked pc id 0
    (fun _ _ => by simp) (fun j hj => codeScope j hj) sourceScope targetScope e he a ha
  cases a <;> exact covered


structure SameLeafAddresses (s t : CPU) : Prop where
  pc : s.pc = t.pc
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5
  state : routine.target s = routine.target t
  key : routine.source s = routine.source t

private theorem accesses_public (op : Op) {s t : CPU} (same : SameLeafAddresses routine s t)
    (fits : memoryFits routine op = true) : op.accesses s = op.accesses t := by
  have key := same.key
  have state := same.state
  change s.reg routine.sourceReg = t.reg routine.sourceReg at key
  change s.reg routine.targetReg = t.reg routine.targetReg at state
  cases op with
  | core op =>
    cases op with
    | core inner =>
      cases inner with
      | scalar ins =>
        obtain ⟨work, n⟩ := ins
        cases work <;> try simp [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations,
          Crypto.RISCV64.Op.accesses, same.pc]
        case load w r ptr off =>
          simp only [memoryFits, decide_eq_true_eq] at fits
          obtain ⟨rfl, _⟩ := fits
          rw [key]
        case store w r ptr off =>
          simp only [memoryFits, decide_eq_true_eq] at fits
          obtain ⟨rfl, _, _⟩ := fits
          rw [state]
      | sub | lui | jal => simp [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.accesses, same.pc]
    | addImmediateWord => simp [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, same.pc]
  | mul | sltu => simp [Op.accesses, same.pc]

private theorem Replay.cons_events {base : Addr} {s t : CPU} {op : Op} {tail : List Op}
    {events : List (List Access)} (run : Replay routine.instructions base s (op :: tail) events t) :
    ∃ rest, events = op.accesses s :: rest ∧ Replay routine.instructions base (op.step s) tail rest t := by
  cases run with
  | step _ _ next => exact ⟨_, rfl, next⟩

theorem leaf_fragment_public {base : Addr} {s t outS outT : CPU} {ops : List Op}
    {left right : List (List Access)} (one : Replay routine.instructions base s ops left outS)
    (other : Replay routine.instructions base t ops right outT) (same : SameLeafAddresses routine s t) {off : Nat}
    (checked : checkLeafPath routine off ops = true) : left = right := by
  induction one generalizing t outT right off with
  | nil => cases other; rfl
  | @step a outA op tail x _ _ nextA ih =>
    obtain ⟨y, rfl, nextB⟩ := other.cons_events
    simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨_, linear⟩, fits⟩, stable⟩, rest⟩ := checked
    rw [accesses_public routine op same fits]
    cases tail with
    | nil => cases nextA; cases nextB; rfl
    | cons next tail =>
      have seq : op.linear = true := by simpa using linear
      have pc := (op.linear_pc seq a).trans ((congrArg (· + BitVec.ofNat 64 op.width) same.pc).trans
        (op.linear_pc seq t).symm)
      have keepA (r : Reg) (h : r ∈ visible routine) := quiet_reg routine op a stable r h
      have keepB (r : Reg) (h : r ∈ visible routine) := quiet_reg routine op t stable r h
      have preserved (r : Reg) (h : r ∈ visible routine) (val : a.reg r = t.reg r) :=
        (keepA r h).trans (val.trans (keepB r h).symm)
      have sameNext : SameLeafAddresses routine (op.step a) (op.step t) :=
        ⟨pc, preserved 1#5 (by simp [visible]) same.link, preserved 2#5 (by simp [visible]) same.stack,
          preserved routine.targetReg (by simp [visible]) same.state, preserved routine.sourceReg (by simp [visible]) same.key⟩
      rw [ih nextB sameNext rest]

end Crypto.Poly1305.RISCV64
