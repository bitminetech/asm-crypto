import Proofs.KzgFrInverse.RISCVQualifiedCode
import Proofs.KzgFrPow.RISCVEqual
import Proofs.KzgFrPow.Canonical
import Proofs.RISCV64.Generated.SailKzgFrInverseQualifiedDecode

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.FrPow.RISCV64.Inverse
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength DecodedBytes CodeLoaded)
open Crypto.X25519.Invert.RISCV64 (Op scalar instruction valid operands_retire)
open Crypto.Kzg.FrInverse (inverseExponent inverse_power decode)
open Crypto.Kzg.FrInverse.Qualified (riscvPrefix)
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (powerBase exponentBase prefixEvents moved high low entered
  moveResult highAddress lowAddress tailJump moveSite highSite lowSite jumpSite entered_mem)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff canExec_cells_eq)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.Kzg.FrSub (modulus ScalarBytes)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

def prefixRegion (base : Addr) : Region := ⟨base, 14⟩

attribute [local irreducible] powerBase

set_option genSizeOf false in
structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : CodeLoaded (readCode cpu.mem) base riscvPrefix
  extent : (prefixRegion base).Valid
  align : base.toNat % 2 = 0
  child : Crypto.Kzg.FrPow.RISCV64.Invocation (powerBase base)
  childCPU : child.cpu = entered cpu
  exponent : (exponentAt child.cpu).value = inverseExponent
  stackCode : (totalStack child.cpu).Disjoint (prefixRegion base)
  resultCode : (resultArea child.cpu).Disjoint (prefixRegion base)

def scope {base : Addr} (c : Invocation base) : BorrowScope where
  shared p := (prefixRegion base).Contains p ∨ (Crypto.Kzg.FrPow.RISCV64.scope (powerBase base) c.child.cpu).shared p
  exclusive := (Crypto.Kzg.FrPow.RISCV64.scope (powerBase base) c.child.cpu).exclusive

structure Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope c).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick cpu, EnvironmentAccess (scope c) (event tick cpu)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  prefixPlacement : ChunkCodePlacement riscvPrefix base c.cpu.mem
  childPlacement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (powerBase base)) c.child.cpu.mem
  ram : ∀ p, (scope c).protected p → RAMWindow p 1

private theorem included {base : Addr} (c : Invocation base) (p : Addr)
    (h : (Crypto.Kzg.FrPow.RISCV64.scope (powerBase base) c.child.cpu).protected p) : (scope c).protected p :=
  h.elim (fun shared => .inl (.inr shared)) Or.inr

private theorem atPrefix {base : Addr} (c : Invocation base) (i : Nat) (h : i < 14) :
    (scope c).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.extent i h))

private theorem one_step {base : Addr} (c : Invocation base) (env : Environment c)
    {tick off : Nat} {op : Op} {s serial : CPU} {m : Machine}
    (site : DecodedBytes decodeChunk Op.width riscvPrefix 0 off op)
    (fit : off + op.width ≤ 12)
    (align : off % 2 = 0)
    (legal : valid op = true)
    (pureAccess : ∀ x, op.accesses x = [.fetch x.pc op.width])
    (pc : serial.pc = base + BitVec.ofNat 64 off)
    (entry : BorrowAgreement (scope c).protected serial s)
    (held : ∀ p, (scope c).protected p → serial.mem.cells p = c.cpu.mem.cells p)
    (board : ScalarBoard m)
    (state : StateAgrees m s) :
    ∃ next : Machine,
      StateAgrees next (op.step (s.write (env.schedule.advance tick s))) ∧
      SystemRegistersAgree m next ∧
      BorrowAgreement (scope c).protected (op.step serial) (op.step (s.write (env.schedule.advance tick s))) ∧
      (∀ {out final events},
        SailRun env.schedule (tick + 1) next (op.step (s.write (env.schedule.advance tick s))) events final out →
        SailRun env.schedule tick m s ([.fetch (base + BitVec.ofNat 64 off) op.width] :: events) final out) := by
  let resumedCPU := s.write (env.schedule.advance tick s)
  let resumed := resumeRAM m resumedCPU.mem
  have nextAgree : BorrowAgreement (scope c).protected serial resumedCPU :=
    entry.trans ⟨rfl, rfl, env.schedule.preserves tick s⟩
  have sitePC : resumedCPU.pc = base + BitVec.ofNat 64 off := nextAgree.pc.symm.trans pc
  have cells (j : Nat) (inside : j < byteLength riscvPrefix + 2) :
      c.cpu.mem.cells (base + BitVec.ofNat 64 j) = resumedCPU.mem.cells (base + BitVec.ofNat 64 j) := by
    have h := atPrefix c j (by change j < 14 at inside; exact inside)
    exact (held _ h).symm.trans (nextAgree.memory _ h)
  have prefixCode : CodeLoaded (readCode resumedCPU.mem) base riscvPrefix := by
    intro j inside
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j (by omega)).symm)).trans (c.code j inside)
  let place := env.prefixPlacement
  have placed : ChunkCodePlacement riscvPrefix base resumedCPU.mem :=
    ⟨place.window, (canExec_cells_eq _ _ _ _ cells).symm.trans place.executable, place.packed⟩
  have b : ScalarBoard resumed := board.replaceRAM _
  have v : StateAgrees resumed resumedCPU := resumeRAM_registers m s _ state.regs
  have even : resumedCPU.pc.toNat % 2 = 0 := by
    have origin := c.align
    rw [sitePC, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨packed, fetched⟩ := placed.site_fetch site sitePC even
  have cert : ChunkImageDecodeAt instruction decodeChunk riscvPrefix resumed site.before.length := by
    apply kzgfrinversequalifiedDecodeAtStarts resumed b.decode
    rw [show checkedKzgFrInverseQualifiedStarts = List.range riscvPrefix.length from by decide +kernel]
    exact List.mem_range.mpr (DecodedBytes.live_chunk site prefixCode).1
  obtain ⟨ast, dec, proj⟩ := certified_packed_chunk_fetched site prefixCode sitePC packed cert
  have supported : OperandMemory resumedCPU (op.accesses resumedCPU) := by
    rw [pureAccess]
    refine ⟨?_, ?_⟩
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Access.permitted, beq_iff_eq, Bool.and_eq_true]
      refine ⟨even, (allPerm_true_iff _ _ _ _).mpr ?_⟩
      intro j hj
      rw [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (allPerm_true_iff _ _ _ _).mp placed.executable _ (by change off + j < 14; omega)
    · intro a h kind
      obtain rfl := List.mem_singleton.mp h
      cases kind
  obtain ⟨next, retired, view, stable⟩ := operands_retire b v even legal supported proj
  have step := stepScalar_of_fetch (b.fetch v.regs.pc v.ram fetched) dec b.compressed retired
  have seen (a : Access) (h : a ∈ op.accesses serial) : a.Within (scope c).protected := by
    rw [pureAccess] at h
    obtain rfl := List.mem_singleton.mp h
    intro j hj
    change (scope c).protected (serial.pc + BitVec.ofNat 64 j)
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact atPrefix c _ (by change j < op.width at hj; omega)
  refine ⟨next, view, (show SystemRegistersAgree m resumed from fun _ _ => rfl).trans stable,
    op.step_agrees nextAgree seen, ?_⟩
  intro out final events run
  have joined := OpSchedule.cons dec proj step run
  have pc' : (s.write (env.schedule.advance tick s)).pc = base + BitVec.ofNat 64 off := sitePC
  simpa only [pureAccess, pc'] using joined

private theorem boot {base : Addr} (c : Invocation base) (env : Environment c) :
    ∃ next start, StateAgrees next start ∧ SystemRegistersAgree env.machine next ∧
      BorrowAgreement (scope c).protected c.child.cpu start ∧
      (∀ {out final events}, SailRun env.schedule 4 next start events final out →
        SailRun env.schedule 0 env.machine c.cpu (prefixEvents base ++ events) final out) := by
  have live0 := BorrowAgreement.refl (scope c).protected c.cpu
  have h0 : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨m1, v1, system1, live1, run1⟩ := one_step c env (tick := 0) moveSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h0 live0 (fun _ _ => rfl) env.board env.initial
  have h1 : (moved c.cpu).pc = base + BitVec.ofNat 64 2 := by change c.cpu.pc + 2#64 = _; rw [c.pc]
  obtain ⟨m2, v2, system2, live2, run2⟩ := one_step c env (tick := 1) highSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h1 live1 (fun _ _ => rfl) (env.board.of_system system1) v1
  have h2 : (high c.cpu).pc = base + BitVec.ofNat 64 6 := by
    change c.cpu.pc + 2#64 + 4#64 = _
    rw [c.pc, BitVec.add_assoc]
    rfl
  obtain ⟨m3, v3, system3, live3, run3⟩ := one_step c env (tick := 2) lowSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h2 live2 (fun _ _ => rfl)
    (env.board.of_system (system1.trans system2)) v2
  have h3 : (low c.cpu).pc = base + BitVec.ofNat 64 10 := by
    change c.cpu.pc + 2#64 + 4#64 + 4#64 = _
    rw [c.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨m4, v4, system4, live4, run4⟩ := one_step c env (tick := 3) jumpSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h3 live3 (fun _ _ => rfl)
    (env.board.of_system (system1.trans (system2.trans system3))) v3
  refine ⟨m4, _, v4, system1.trans (system2.trans (system3.trans system4)), ?_, ?_⟩
  · rw [c.childCPU]
    exact live4
  · intro out final events run
    simpa only [prefixEvents, BitVec.add_zero, List.cons_append, List.nil_append] using
      run1 (run2 (run3 (run4 run)))

private theorem child_code {base : Addr} (c : Invocation base) {start : CPU}
    (agreement : BorrowAgreement (scope c).protected c.child.cpu start) :
    LinkedCodeLoaded (powerBase base) start.mem := by
  refine ⟨?_, ?_⟩
  · intro r j within
    have cells := agreement.memory _ (included c _ (c.child.code_held r j (by omega)))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cells.symm)).trans (c.child.code.bytes r j within)
  · intro r j within
    have cells := agreement.memory _ (included c _ (c.child.code_held r j (by omega)))
    simpa only [Arm64.Memory.perm, ← cells] using c.child.code.readOnly r j within

private theorem child_place {base : Addr} (c : Invocation base) (env : Environment c) {start : CPU}
    (agreement : BorrowAgreement (scope c).protected c.child.cpu start) (r : Routine) :
    ChunkCodePlacement r.bytes (r.address (powerBase base)) start.mem := by
  let child := env.childPlacement r
  refine ⟨child.window, ?_, child.packed⟩
  exact (canExec_cells_eq _ _ _ _
    (fun j h => agreement.memory _ (included c _ (c.child.code_held r j h)))).symm.trans child.executable

def resultBytes (s out : CPU) : ScalarBytes :=
  toLE 32 (readLimbs out.mem (s.reg 11)).value

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  status : out.reg 10 = 0
  calleeSaved : ∀ i : Fin 13, out.reg (saved[i.val]?.getD 0) = c.cpu.reg (saved[i.val]?.getD 0)
  globalPointer : out.reg 3 = c.cpu.reg 3
  threadPointer : out.reg 4 = c.cpu.reg 4
  equivalent : resultBytes c.cpu out = FrInverse.referenceBytes (inputBytes c.cpu)
  canonical : ofLE (resultBytes c.cpu out) < modulus
  decoded : decode (resultBytes c.cpu out) = Fr.inverse (decode (inputBytes c.cpu))
  frame : ∀ p, (scope c).protected p → ¬(scope c).exclusive p → out.mem.cells p = c.cpu.mem.cells p

noncomputable def events {base : Addr} (c : Invocation base) := prefixEvents base ++ Events c.child

private theorem prefix_rights {base : Addr} (c : Invocation base)
    (e : List Access) (hit : e ∈ prefixEvents base) (a : Access) (member : a ∈ e) :
    CallAccess (scope c) (memoryEvent a) := by
  have fetch (off len : Nat) (fit : off + len ≤ 14) :
      CallAccess (scope c) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) len)) := by
    refine ⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩
    rintro _ ⟨j, inside, rfl⟩
    change j < len at inside
    change (scope c).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact atPrefix c _ (by omega)
  simp only [prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  all_goals obtain rfl := List.mem_singleton.mp member
  · simpa using fetch 0 2 (by decide)
  · exact fetch 2 4 (by decide)
  · exact fetch 6 4 (by decide)
  · exact fetch 10 2 (by decide)

private theorem schedule {base : Addr} (c : Invocation base) (env : Environment c) :
    ∃ out final, SailRun env.schedule 0 env.machine c.cpu (events c) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final ∧ Result c out ∧
      ∀ e ∈ events c, ∀ a ∈ e, CallAccess (scope c) (memoryEvent a) := by
  obtain ⟨machine, start, view, system, incoming, head⟩ := boot c env
  obtain ⟨small, facts⟩ := c.child.borrowed.serial_result
  have ownedChild := small.borrowed_accesses (restricted_scope (Crypto.Kzg.FrPow.RISCV64.scope
    (powerBase base) c.child.cpu) c.child.cpu.mem)
  have localRights (e : List Access) (hit : e ∈ Events c.child) (a : Access) (seen : a ∈ e) :
      CallAccess (scope c) (memoryEvent a) := by
    obtain ⟨read, write, release, protect⟩ := ownedChild e hit a seen
    exact ⟨fun p h => included c p (read p h), write, release, protect⟩
  obtain ⟨endState, path, restricted, frame⟩ := small.restore
    (Crypto.Kzg.FrPow.RISCV64.scope (powerBase base) c.child.cpu) c.child.cpu rfl
  have code (r : Routine) (i : Nat) (fits : i < byteLength r.bytes) :
      (scope c).protected (r.address (powerBase base) + BitVec.ofNat 64 i) :=
    included c _ (c.child.code_held r i (by omega))
  obtain ⟨out, executed, agreed⟩ :=
    path.scheduled env.schedule 4 incoming (fun e h a seen => within_scope (localRights e h a seen)) code
  obtain ⟨final, sail, finalView, sys⟩ := scheduled_transfer_preserves_system executed
    (child_code c incoming) (child_place c env incoming)
    (fun p ⟨r, j, fit, hit⟩ => hit ▸ included c _ (c.child.code_held r j fit))
    env.ram localRights (env.board.of_system system) view
  obtain ⟨gp, tp⟩ := path.keeps_global_registers c.child.code
  have originalAgreement : BorrowAgreement (Crypto.Kzg.FrPow.RISCV64.scope (powerBase base) c.child.cpu).protected endState out :=
    ⟨agreed.pc, agreed.registers, fun p h => agreed.memory p (included c p h)⟩
  have child := transport_result c.child facts restricted originalAgreement frame gp tp
  have sameInput : inputBytes c.child.cpu = inputBytes c.cpu := by
    unfold inputBytes sourceArea
    rw [c.childCPU, entered_mem]
    change toLE 32 (readLimbs c.cpu.mem ((entered c.cpu).reg 10)).value = _
    rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_source]
    rfl
  have sameOutput : outputBytes c.child.cpu out = resultBytes c.cpu out := by
    unfold outputBytes resultArea resultBytes
    rw [c.childCPU]
    change toLE 32 (readLimbs out.mem ((entered c.cpu).reg 12)).value = _
    rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_result]
  have exp : exponentValue (exponentBytes c.child.cpu) = inverseExponent := by
    rw [exponentValue, exponentBytes, ofLE_toLE, c.exponent]
    exact Nat.mod_eq_of_lt (by decide +kernel)
  have equiv : resultBytes c.cpu out = FrInverse.referenceBytes (inputBytes c.cpu) := by
    rw [← sameOutput, child.output, FrPow.referenceBytes, exp, sameInput,
      FrInverse.referenceBytes, inverse_power]
  have reg (r : Crypto.RISCV64.Reg) (a : r ≠ 11) (b : r ≠ 12) :
      c.child.cpu.reg r = c.cpu.reg r := by
    rw [c.childCPU]
    exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu r a b
  refine ⟨out, final, head sail, finalView, system.trans sys, ⟨child.pc.trans (reg _ (by decide) (by decide)),
    child.stack.trans (reg _ (by decide) (by decide)), child.status, ?_,
    child.globalPointer.trans (reg _ (by decide) (by decide)),
    child.threadPointer.trans (reg _ (by decide) (by decide)), equiv, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact (child.saved i).trans (reg _ (by fin_cases i <;> decide) (by fin_cases i <;> decide))
  · rw [← sameOutput, child.output]
    exact reference_canonical _ _
  · rw [← sameOutput, child.output, reference_decoded, exp, sameInput, inverse_power]
  · intro p h away
    exact (agreed.memory p h).symm.trans ((frame p away).trans (by rw [c.childCPU, entered_mem]))
  · intro e h a seen
    rcases List.mem_append.mp h with prefixHit | tailHit
    · exact prefix_rights c e prefixHit a seen
    · exact localRights e tailHit a seen

def stepBound : Nat := serialBound + 4

def specification : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call := Invocation
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope := scope
  accesses := List.map memoryEvent
  environmentAccess env tick state := env.event tick state.1
  permittedEnvironment env tick state := env.permitted tick state.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := fun c env events out =>
    SailRun env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2
  costed := fun c env profile events out cost =>
    (SailRun env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
      StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2) ∧ cost = (events.map profile).sum
  samePublic := fun a b => PublicCall a.child b.child

namespace kzg_fr_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, final, run, view, system, result, rights⟩ := schedule c env
    refine ⟨(out, final), events c, ⟨run, view, system⟩, ?_, result, ?_⟩
    · change (events c).length ≤ stepBound
      have child := serial_events_bound c.child.borrowed.cpu
      simp only [events, prefixEvents, List.length_append, List.length_cons, List.length_nil, stepBound, Events]
      omega
    · intro e h a inside
      obtain ⟨access, hit, rfl⟩ := List.mem_map.mp inside
      exact rights e h access hit
  · intro base a b envA envB same profile
    obtain ⟨outA, finalA, runA, viewA, sysA, _, _⟩ := schedule a envA
    obtain ⟨outB, finalB, runB, viewB, sysB, _, _⟩ := schedule b envB
    have exp (c : Invocation base) : exponentAt c.child.borrowed.cpu = exponentAt c.child.cpu := by
      simp only [exponentAt, Crypto.Kzg.FrPow.RISCV64.Invocation.borrowed, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
        Crypto.BlsFp6Mul.RISCV64.restricted_read64]
      rfl
    have sameEntry : PublicCall a.child.borrowed b.child.borrowed :=
      ⟨same.stack, same.source, same.exponent, same.destination, same.link,
        (exp a).trans (same.value.trans (exp b).symm)⟩
    have trace : events a = events b := congrArg (prefixEvents base ++ ·) (serial_events_public sameEntry)
    rw [← trace] at runB
    exact ⟨(outA, finalA), (outB, finalB), events a, _, ⟨⟨runA, viewA, sysA⟩, rfl⟩, ⟨⟨runB, viewB, sysB⟩, rfl⟩⟩

end kzg_fr_inverse

end Crypto.Kzg.FrPow.RISCV64.Inverse

namespace Crypto.Kzg.FrInverse.Qualified.RISCV64.kzg_fr_inverse

theorem equal : Crypto.Baseline.Stateless.Equal Crypto.Kzg.FrPow.RISCV64.Inverse.kzg_fr_inverse.requirements :=
  Crypto.Kzg.FrPow.RISCV64.Inverse.kzg_fr_inverse.equal

#print axioms equal

end Crypto.Kzg.FrInverse.Qualified.RISCV64.kzg_fr_inverse
