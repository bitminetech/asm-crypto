import Proofs.Poly1305.X86Replay
import Proofs.X86_64.TracePaths

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf DataByte Event)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Keccak256 (byteLength)

structure LeafImage where
  bytes : List (Array UInt8)
  body : List Instr
  sourceReg : GPR
  targetReg : GPR
  sourceBytes : Nat
  targetBytes : Nat

def LeafImage.code (img : LeafImage) : List Instr := img.body ++ [returnInstr]
def LeafImage.source (img : LeafImage) (s : Cpu) := s.regs.get img.sourceReg
def LeafImage.target (img : LeafImage) (s : Cpu) := s.regs.get img.targetReg
def linkPtr (s : Cpu) := s.regs.get .rsp

structure LeafGrants (img : LeafImage) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  code : ∀ j < byteLength img.bytes, canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readsSource : ∀ j < img.sourceBytes, canonical (img.source s + BitVec.ofNat 64 j) = true ∧ authority.readable (img.source s + BitVec.ofNat 64 j)
  writesTarget : ∀ j < img.targetBytes, canonical (img.target s + BitVec.ofNat 64 j) = true ∧ authority.writable (img.target s + BitVec.ofNat 64 j)
  readsLink : ∀ j < 8, canonical (linkPtr s + BitVec.ofNat 64 j) = true ∧ authority.readable (linkPtr s + BitVec.ofNat 64 j)

structure SameLeafAddresses (img : LeafImage) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  source : img.source s = img.source t
  target : img.target s = img.target t
  stack : linkPtr s = linkPtr t

def leafScalar (op : Op) : Option ScalarForm :=
  match op with
  | .mov .q dst src => some (.mov .q dst src)
  | .bin k .q dst src => some (.bin k .q dst src)
  | .shift .shr .q (.reg r false) (.imm8 n) => some (.shr .q (.reg r) n)
  | .ret => some .ret
  | _ => none

theorem leafScalar_sound (i : Instr) (known : (leafScalar i.op).isSome = true) : ScalarLeaf i := by
  obtain ⟨op, len⟩ := i
  change (leafScalar op).isSome = true at known
  have sound (m : ScalarForm) (h : leafScalar op = some m) : op = m.op := by
    unfold leafScalar at h
    split at h <;> simp_all [ScalarForm.op]
    all_goals subst m <;> rfl
  cases found : leafScalar op with
  | none => simp [found] at known
  | some m => exact ⟨m, sound m found⟩

structure LeafRules (img : LeafImage) : Prop where
  form : ∀ i ∈ img.code, LocalForm i
  accesses : ∀ s i, i ∈ img.code →
    (localAccesses s i = some []) ∨ (localAccesses s i = some [⟨false, linkPtr s, 8⟩]) ∨
      (∃ off, off + 8 ≤ img.sourceBytes ∧ localAccesses s i = some [⟨false, img.source s + BitVec.ofNat 64 off, 8⟩]) ∨
      (∃ off, off + 8 ≤ img.targetBytes ∧ localAccesses s i = some [⟨true, img.target s + BitVec.ofNat 64 off, 8⟩])
  context : ∀ i ∈ img.body, ∀ s : Cpu, s.ms = none →
    (step i s).ms = none ∧ img.source (step i s) = img.source s ∧ img.target (step i s) = img.target s ∧
      linkPtr (step i s) = linkPtr s
  publicAccesses : ∀ {s t : Cpu}, SameLeafAddresses img s t → ∀ i ∈ img.code, localAccesses s i = localAccesses t i

private theorem permitted {img : LeafImage} (rules : LeafRules img) {base : Val} {authority : Authority} {s : Cpu}
    {i : Instr} (entry : LeafGrants img base authority s) (member : i ∈ img.code) {off : Nat}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ byteLength img.bytes) :
    ∃ data, localAccesses s i = some data ∧ PermittedAccesses authority s i data := by
  have fetch : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ authority.executable p := by
    rintro p ⟨j, hj, rfl⟩
    change j < i.len at hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.code _ (by omega)
  rcases rules.accesses s i member with none | ret | load | store
  · exact ⟨[], none, fetch, by simp⟩
  · refine ⟨_, ret, fetch, ?_⟩
    rintro a hit p ⟨j, hj, rfl⟩
    obtain rfl := List.mem_singleton.mp hit
    exact entry.readsLink _ hj
  · obtain ⟨k, hk, reads⟩ := load
    refine ⟨_, reads, fetch, ?_⟩
    rintro a hit p ⟨j, hj, rfl⟩
    obtain rfl := List.mem_singleton.mp hit
    change j < 8 at hj
    change canonical (img.source s + BitVec.ofNat 64 k + BitVec.ofNat 64 j) = true ∧
      authority.readable (img.source s + BitVec.ofNat 64 k + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.readsSource _ (by omega)
  · obtain ⟨k, hk, writes⟩ := store
    refine ⟨_, writes, fetch, ?_⟩
    rintro a hit p ⟨j, hj, rfl⟩
    obtain rfl := List.mem_singleton.mp hit
    change j < 8 at hj
    change canonical (img.target s + BitVec.ofNat 64 k + BitVec.ofNat 64 j) = true ∧
      authority.writable (img.target s + BitVec.ofNat 64 k + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.writesTarget _ (by omega)

theorem LocalForm.next_pc {s : Cpu} {i : Instr} (form : LocalForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | scalar known => exact Crypto.X86_64.linear_pc known live after linear
  | conditional d r len same =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip]

  | multiply r len same =>
    subst i
    simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, imulrEncodable]

  | multiplyLow d r imm len same =>
    subst i
    cases imm <;>
      simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, imulrEncodable]
  | multiplyMemory ea len unlocked same =>
    subst i
    change (step (Crypto.X86_64.mulOperand (.mem ea) len) s).rip = _
    rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
    rfl

def checkLeafPath (img : LeafImage) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt img.bytes off = some i ∧ off + i.len ≤ byteLength img.bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || (Crypto.X86_64.linear i && decide (i.op ≠ .ret))) && checkLeafPath img (off + i.len) tail

private theorem prefix_member {img : LeafImage} {i : Instr} (member : i ∈ img.code) (noRet : i.op ≠ .ret) :
    i ∈ img.body := by
  rcases List.mem_append.mp member with hit | ret
  · exact hit
  · exact (noRet (congrArg Instr.op (List.mem_singleton.mp ret))).elim

theorem leaf_fragment {img : LeafImage} (rules : LeafRules img) {base : Val} {authority : Authority} {s : Cpu}
    {off : Nat} {code : List Instr} (checked : checkLeafPath img off code = true) (inProgram : ∀ i ∈ code, i ∈ img.code)
    (pc : s.rip = base + BitVec.ofNat 64 off) (loadedCode : loaded img.bytes base s)
    (live : s.ms = none) (entry : LeafGrants img base authority s)
    (separation : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay img.bytes base authority s code events (execute code s) := by
  induction code generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons i tail ih =>
    simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨decoded, span, bound⟩, linear⟩, rest⟩ := checked
    have member : i ∈ img.code := inProgram i (by simp)
    have form := rules.form i member
    obtain ⟨data, observed, grants⟩ := permitted rules entry member pc span
    have fetched := fetch_loaded loadedCode pc bound decoded
    cases tail with
    | nil => exact ⟨_, .step live fetched form observed grants (.nil _)⟩
    | cons next restOps =>
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
      obtain ⟨after, sourceEq, targetEq, linkEq⟩ := rules.context i (prefix_member member ordinary.2) s live
      have nextPC := form.next_pc live after ordinary.1
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have afterGrants : LeafGrants img base authority (step i s) := by
        refine ⟨entry.code, ?_, ?_, ?_⟩
        · rw [sourceEq]; exact entry.readsSource
        · rw [targetEq]; exact entry.writesTarget
        · rw [linkEq]; exact entry.readsLink
      have nextCode : loaded img.bytes base (step i s) := by
        obtain ⟨effect, touches, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
        intro j inside
        let a := base + BitVec.ofNat 64 j
        have noStore : ¬effect.touches a := by
          intro hit
          obtain ⟨access, present, writes, atByte⟩ := touches _ hit
          have can := (grants.2 access present a atByte).2
          exact separation a (entry.code j inside).2 (by simpa [writes] using can)
        change UInt8.ofBitVec ((step i s).mem.read a) = _
        rw [memory, effect.frame _ _ noStore]
        exact loadedCode j inside
      obtain ⟨events, later⟩ := ih rest (fun j hit => inProgram j (List.mem_cons_of_mem _ hit))
        nextPC nextCode after afterGrants
      exact ⟨_, .step live fetched form observed grants later⟩

theorem leaf_fragment_with_accesses {img : LeafImage} (rules : LeafRules img) {base : Val} {authority : Authority} {s : Cpu}
    {off : Nat} {code : List Instr} (checked : checkLeafPath img off code = true) (inProgram : ∀ i ∈ code, i ∈ img.code)
    (pc : s.rip = base + BitVec.ofNat 64 off) (loadedCode : loaded img.bytes base s)
    (live : s.ms = none) (entry : LeafGrants img base authority s)
    {scope : BorrowScope}
    (codeScope : ∀ j < byteLength img.bytes, scope.protected (base + BitVec.ofNat 64 j))
    (readScope : ∀ j < img.sourceBytes, scope.protected (img.source s + BitVec.ofNat 64 j))
    (stackScope : ∀ j < 8, scope.protected (linkPtr s + BitVec.ofNat 64 j))
    (writeScope : ∀ j < img.targetBytes, scope.exclusive (img.target s + BitVec.ofNat 64 j))
    (separation : ∀ j < byteLength img.bytes, ¬scope.exclusive (base + BitVec.ofNat 64 j)) :
    ∃ events, Replay img.bytes base authority s code events (execute code s) ∧
      ∀ e ∈ events, CallAccess scope (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2) := by
  induction code generalizing s off with
  | nil => exact ⟨[], .nil s, by simp⟩
  | cons i tail ih =>
    simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨decoded, span, bound⟩, linear⟩, rest⟩ := checked
    have member : i ∈ img.code := inProgram i (by simp)
    have form := rules.form i member
    obtain ⟨data, observed, grants⟩ := permitted rules entry member pc span
    have fetched := fetch_loaded loadedCode pc bound decoded
    have writeFitted (p : Val) (hit : Crypto.X86_64.ObservedByte data true p) : scope.exclusive p := by
      rcases rules.accesses s i member with no | ret | load | store
      · rw [observed, Option.some.injEq] at no
        subst data
        simp [Crypto.X86_64.ObservedByte] at hit
      · rw [observed, Option.some.injEq] at ret
        subst data
        simp [Crypto.X86_64.ObservedByte] at hit
      · obtain ⟨k, _, load⟩ := load
        rw [observed, Option.some.injEq] at load
        subst data
        simp [Crypto.X86_64.ObservedByte] at hit
      · obtain ⟨k, hk, store⟩ := store
        rw [observed, Option.some.injEq] at store
        subst data
        obtain ⟨a, ha, _, j, hj, rfl⟩ := hit
        obtain rfl := List.mem_singleton.mp ha
        change j < 8 at hj
        change scope.exclusive (img.target s + BitVec.ofNat 64 k + BitVec.ofNat 64 j)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact writeScope _ (by omega)
    have owned : CallAccess scope (Crypto.X86_64.ReportedAccess s.rip i data) := by
      refine ⟨?_, writeFitted, fun _ h => h.elim, fun _ h => h.elim⟩
      intro p hit
      rcases hit with ⟨j, hj, rfl⟩ | hit
      · change j < i.len at hj
        change scope.protected (s.rip + BitVec.ofNat 64 j)
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact codeScope _ (by omega)
      · rcases rules.accesses s i member with no | ret | load | store
        · rw [observed, Option.some.injEq] at no
          subst data
          simp [Crypto.X86_64.ObservedByte] at hit
        · rw [observed, Option.some.injEq] at ret
          subst data
          obtain ⟨a, ha, _, j, hj, rfl⟩ := hit
          obtain rfl := List.mem_singleton.mp ha
          exact stackScope _ hj
        · obtain ⟨k, hk, load⟩ := load
          rw [observed, Option.some.injEq] at load
          subst data
          obtain ⟨a, ha, _, j, hj, rfl⟩ := hit
          obtain rfl := List.mem_singleton.mp ha
          change j < 8 at hj
          change scope.protected (img.source s + BitVec.ofNat 64 k + BitVec.ofNat 64 j)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact readScope _ (by omega)
        · obtain ⟨k, _, store⟩ := store
          rw [observed, Option.some.injEq] at store
          subst data
          simp [Crypto.X86_64.ObservedByte] at hit
    cases tail with
    | nil =>
      refine ⟨_, .step live fetched form observed grants (.nil _), ?_⟩
      intro e hit
      obtain rfl := List.mem_singleton.mp hit
      exact owned
    | cons next restOps =>
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
      obtain ⟨after, sourceEq, targetEq, linkEq⟩ := rules.context i (prefix_member member ordinary.2) s live
      have nextPC := form.next_pc live after ordinary.1
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have afterGrants : LeafGrants img base authority (step i s) := by
        refine ⟨entry.code, ?_, ?_, ?_⟩
        · rw [sourceEq]; exact entry.readsSource
        · rw [targetEq]; exact entry.writesTarget
        · rw [linkEq]; exact entry.readsLink
      have nextCode : loaded img.bytes base (step i s) := by
        obtain ⟨effect, touches, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
        intro j inside
        let a := base + BitVec.ofNat 64 j
        have noStore : ¬effect.touches a := by
          intro hit
          exact separation j inside (writeFitted a (touches _ hit))
        change UInt8.ofBitVec ((step i s).mem.read a) = _
        rw [memory, effect.frame _ _ noStore]
        exact loadedCode j inside
      obtain ⟨events, later, bounds⟩ := ih rest (fun j hit => inProgram j (List.mem_cons_of_mem _ hit))
        nextPC nextCode after afterGrants
        (by rw [sourceEq]; exact readScope) (by rw [linkEq]; exact stackScope)
        (by rw [targetEq]; exact writeScope)
      refine ⟨_, .step live fetched form observed grants later, ?_⟩
      intro e hit
      rcases List.mem_cons.mp hit with rfl | hit
      · exact owned
      · exact bounds e hit

private theorem Replay.cons_events {bytes : List (Array UInt8)} {base : Val} {authority : Authority}
    {s t : Cpu} {i : Instr} {tail : List Instr} {events : List Event} (run : Replay bytes base authority s (i :: tail) events t) :
    ∃ data rest, localAccesses s i = some data ∧ events = (s.rip, i, data) :: rest ∧ s.ms = none ∧
      Replay bytes base authority (X86.step i s) tail rest t := by
  cases run with
  | step live _ _ observed _ later => exact ⟨_, _, observed, rfl, live, later⟩

theorem leaf_public_trace {img : LeafImage} (rules : LeafRules img) {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {ops : List Instr} {left right : List Event} (one : Replay img.bytes base a s ops left outS)
    (other : Replay img.bytes base b t ops right outT) (same : SameLeafAddresses img s t)
    {off : Nat} (checked : checkLeafPath img off ops = true) (inProgram : ∀ i ∈ ops, i ∈ img.code) : left = right := by
  induction one generalizing t outT right off with
  | nil => cases other; rfl
  | @step s outA i tail traceA dataA liveA _ form observedA _ laterA ih =>
    obtain ⟨dataB, traceB, observedB, rfl, liveB, laterB⟩ := other.cons_events
    have member := inProgram i (by simp)
    have dataEq := Option.some.inj (observedA.symm.trans ((rules.publicAccesses same i member).trans observedB))
    rw [dataEq, same.pc]
    cases tail with
    | nil => cases laterA; cases laterB; rfl
    | cons next rest =>
      simp only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] at checked
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using checked.1.2
      have within := prefix_member member ordinary.2
      obtain ⟨readyA, inA, outA, stackA⟩ := rules.context i within s liveA
      obtain ⟨readyB, inB, outB, stackB⟩ := rules.context i within t liveB
      have pcEq : (step i s).rip = (step i t).rip := by
        rw [form.next_pc liveA readyA ordinary.1, form.next_pc liveB readyB ordinary.1, same.pc]
      have stable : SameLeafAddresses img (step i s) (step i t) :=
        ⟨pcEq, inA.trans (same.source.trans inB.symm), outA.trans (same.target.trans outB.symm),
          stackA.trans (same.stack.trans stackB.symm)⟩
      have remaining : checkLeafPath img (off + i.len) (next :: rest) = true := by
        simpa only [checkLeafPath, Bool.and_eq_true, decide_eq_true_eq] using checked.2
      rw [ih laterB stable remaining (fun j hit => inProgram j (List.mem_cons_of_mem _ hit))]

end Crypto.Poly1305.X86_64
