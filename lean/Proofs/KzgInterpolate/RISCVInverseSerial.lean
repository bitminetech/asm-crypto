import Proofs.KzgInterpolate.RISCVInverseCall
import Proofs.KzgBatchInverse.RISCVReturned
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

namespace Crypto.Kzg.FrPow.RISCV64.Inverse.Interpolation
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


open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_read64)
open Crypto.Kzg.BatchInverse.RISCV64 (ChildReturn)

variable {parent : BorrowScope}

structure Ambient {base : Addr} (c : Invocation base) (parent : BorrowScope) where
  schedule : MemorySchedule parent.protected
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  prefixPlacement : ChunkCodePlacement riscvPrefix base c.cpu.mem
  childPlacement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (powerBase base)) c.child.cpu.mem
  ram : ∀ p, parent.protected p → RAMWindow p 1
  held : ∀ p, (scope c).protected p → parent.protected p
  use : ∀ p, (scope c).exclusive p → parent.exclusive p

private theorem included {base : Addr} (c : Invocation base) (p : Addr)
    (h : (Crypto.Kzg.FrPow.RISCV64.scope (powerBase base) c.child.cpu).protected p) : (scope c).protected p :=
  h.elim (fun shared => .inl (.inr shared)) Or.inr

private theorem atPrefix {base : Addr} (c : Invocation base) (i : Nat) (h : i < 14) :
    (scope c).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.extent i h))

private theorem one_step {base : Addr} (c : Invocation base) (env : Ambient c parent)
    {tick off : Nat} {op : Op} {s serial : CPU} {m : Machine}
    (site : DecodedBytes decodeChunk Op.width riscvPrefix 0 off op)
    (fit : off + op.width ≤ 12)
    (align : off % 2 = 0)
    (legal : valid op = true)
    (pureAccess : ∀ x, op.accesses x = [.fetch x.pc op.width])
    (pc : serial.pc = base + BitVec.ofNat 64 off)
    (entry : BorrowAgreement parent.protected serial s)
    (held : ∀ p, parent.protected p → serial.mem.cells p = c.cpu.mem.cells p)
    (board : ScalarBoard m)
    (state : StateAgrees m s) :
    ∃ next : Machine,
      StateAgrees next (op.step (s.write (env.schedule.advance tick s))) ∧
      SystemRegistersAgree m next ∧
      BorrowAgreement parent.protected (op.step serial) (op.step (s.write (env.schedule.advance tick s))) ∧
      (∀ {out final events},
        SailRun env.schedule (tick + 1) next (op.step (s.write (env.schedule.advance tick s))) events final out →
        SailRun env.schedule tick m s ([.fetch (base + BitVec.ofNat 64 off) op.width] :: events) final out) := by
  let resumedCPU := s.write (env.schedule.advance tick s)
  let resumed := resumeRAM m resumedCPU.mem
  have nextAgree : BorrowAgreement parent.protected serial resumedCPU :=
    entry.trans ⟨rfl, rfl, env.schedule.preserves tick s⟩
  have sitePC : resumedCPU.pc = base + BitVec.ofNat 64 off := nextAgree.pc.symm.trans pc
  have cells (j : Nat) (inside : j < byteLength riscvPrefix + 2) :
      c.cpu.mem.cells (base + BitVec.ofNat 64 j) = resumedCPU.mem.cells (base + BitVec.ofNat 64 j) := by
    have h := env.held _ (atPrefix c j (by change j < 14 at inside; exact inside))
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
  have seen (a : Access) (h : a ∈ op.accesses serial) : a.Within parent.protected := by
    rw [pureAccess] at h
    obtain rfl := List.mem_singleton.mp h
    intro j hj
    change parent.protected (serial.pc + BitVec.ofNat 64 j)
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact env.held _ (atPrefix c _ (by change j < op.width at hj; omega))
  refine ⟨next, view, (show SystemRegistersAgree m resumed from fun _ _ => rfl).trans stable,
    op.step_agrees nextAgree seen, ?_⟩
  intro out final events run
  have joined := OpSchedule.cons dec proj step run
  have pc' : (s.write (env.schedule.advance tick s)).pc = base + BitVec.ofNat 64 off := sitePC
  simpa only [pureAccess, pc'] using joined

private theorem boot {base : Addr} (c : Invocation base) (env : Ambient c parent) (tick : Nat) :
    ∃ next start, StateAgrees next start ∧ SystemRegistersAgree env.machine next ∧
      BorrowAgreement parent.protected c.child.cpu start ∧
      (∀ {out final events}, SailRun env.schedule (tick + 4) next start events final out →
        SailRun env.schedule tick env.machine c.cpu (prefixEvents base ++ events) final out) := by
  have live0 := BorrowAgreement.refl parent.protected c.cpu
  have h0 : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨m1, v1, system1, live1, run1⟩ := one_step c env (tick := tick + 0) moveSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h0 live0 (fun _ _ => rfl) env.board env.initial
  have h1 : (moved c.cpu).pc = base + BitVec.ofNat 64 2 := by change c.cpu.pc + 2#64 = _; rw [c.pc]
  obtain ⟨m2, v2, system2, live2, run2⟩ := one_step c env (tick := tick + 1) highSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h1 live1 (fun _ _ => rfl) (env.board.of_system system1) v1
  have h2 : (high c.cpu).pc = base + BitVec.ofNat 64 6 := by
    change c.cpu.pc + 2#64 + 4#64 = _
    rw [c.pc, BitVec.add_assoc]
    rfl
  obtain ⟨m3, v3, system3, live3, run3⟩ := one_step c env (tick := tick + 2) lowSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h2 live2 (fun _ _ => rfl)
    (env.board.of_system (system1.trans system2)) v2
  have h3 : (low c.cpu).pc = base + BitVec.ofNat 64 10 := by
    change c.cpu.pc + 2#64 + 4#64 + 4#64 = _
    rw [c.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨m4, v4, system4, live4, run4⟩ := one_step c env (tick := tick + 3) jumpSite (by decide) (by decide)
    (by decide +kernel) (fun _ => rfl) h3 live3 (fun _ _ => rfl)
    (env.board.of_system (system1.trans (system2.trans system3))) v3
  refine ⟨m4, _, v4, system1.trans (system2.trans (system3.trans system4)), ?_, ?_⟩
  · rw [c.childCPU]
    exact live4
  · intro out final events run
    simpa only [prefixEvents, BitVec.add_zero, List.cons_append, List.nil_append] using
      run1 (run2 (run3 (run4 run)))

private theorem child_code {base : Addr} (c : Invocation base) (env : Ambient c parent) {start : CPU}
    (agreement : BorrowAgreement parent.protected c.child.cpu start) :
    LinkedCodeLoaded (powerBase base) start.mem := by
  refine ⟨?_, ?_⟩
  · intro r j within
    have cells := agreement.memory _ (env.held _ (included c _ (c.child.code_held r j (by omega))))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cells.symm)).trans (c.child.code.bytes r j within)
  · intro r j within
    have cells := agreement.memory _ (env.held _ (included c _ (c.child.code_held r j (by omega))))
    simpa only [Arm64.Memory.perm, ← cells] using c.child.code.readOnly r j within

private theorem child_place {base : Addr} (c : Invocation base) (env : Ambient c parent) {start : CPU}
    (agreement : BorrowAgreement parent.protected c.child.cpu start) (r : Routine) :
    ChunkCodePlacement r.bytes (r.address (powerBase base)) start.mem := by
  let child := env.childPlacement r
  refine ⟨child.window, ?_, child.packed⟩
  exact (canExec_cells_eq _ _ _ _
    (fun j h => agreement.memory _ (env.held _ (included c _ (c.child.code_held r j h))))).symm.trans child.executable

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


structure Nested {base : Addr} (c : Invocation base) (env : Ambient c parent) (tick : Nat)
    (es : List (List Access)) (final : Machine) (out : CPU) : Prop where
  path : SailRun env.schedule tick env.machine c.cpu es final out
  state : StateAgrees final out
  system : SystemRegistersAgree env.machine final
  agree : BorrowAgreement parent.protected (serial c.child.cpu) out
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  access : ∀ e ∈ es, ∀ a ∈ e, CallAccess parent (memoryEvent a)

theorem nested {base : Addr} (c : Invocation base) (env : Ambient c parent) (tick : Nat) :
    ∃ final out, Nested c env tick (BatchInverse.RISCV64.Inversion.trace c) final out := by
  obtain ⟨machine,start,view,system,incoming,head⟩ := boot c env tick
  have value : exponentAt c.child.borrowed.cpu = exponentAt c.child.cpu := by
    simp only [exponentAt, FrPow.RISCV64.Invocation.borrowed,view_mem,readLimbs,restricted_read64]
    rfl
  have publicState : PublicCall c.child.borrowed c.child := ⟨rfl,rfl,rfl,rfl,rfl,value⟩
  have same := serial_events_public publicState
  have owned := c.child.borrowed.serial_result.1.borrowed_accesses
    (restricted_scope (FrPow.RISCV64.scope (powerBase base) c.child.cpu) c.child.cpu.mem)
  rw [same] at owned
  have rights (e : List Access) (hit : e ∈ serialEvents c.child.cpu) (a : Access) (seen : a ∈ e) :
      CallAccess parent (memoryEvent a) := by
    obtain ⟨read,write,release,protect⟩ := owned e hit a seen
    exact ⟨fun p h => env.held p (included c p (read p h)),fun p h => env.use p (write p h),release,protect⟩
  have path := c.child.serial_result.1
  obtain ⟨out,executed,agreed⟩ := path.scheduled env.schedule (tick + 4) incoming
    (fun e h a seen => within_scope (rights e h a seen))
    (fun r i fits => env.held _ (included c _ (c.child.code_held r i (by omega))))
  obtain ⟨final,sail,finalView,sys⟩ := scheduled_transfer_preserves_system executed
    (child_code c env incoming) (child_place c env incoming)
    (fun p ⟨r,j,fit,hit⟩ => hit ▸ env.held _ (included c _ (c.child.code_held r j fit)))
    env.ram rights (env.board.of_system system) view
  obtain ⟨gp,tp⟩ := path.keeps_global_registers c.child.code
  have reg (r : Crypto.RISCV64.Reg) (a : r ≠ 11) (b : r ≠ 12) :
      c.child.cpu.reg r = c.cpu.reg r := by
    rw [c.childCPU]
    exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu r a b
  refine ⟨final,out,head sail,finalView,system.trans sys,agreed,?_,?_,?_⟩
  · exact (show out.reg 3#5 = (serial c.child.cpu).reg 3#5 by
      unfold CPU.reg; rw [agreed.registers]).trans (gp.trans (reg _ (by decide) (by decide)))
  · exact (show out.reg 4#5 = (serial c.child.cpu).reg 4#5 by
      unfold CPU.reg; rw [agreed.registers]).trans (tp.trans (reg _ (by decide) (by decide)))
  intro e hit a seen
  rcases List.mem_append.mp hit with early | late
  · have k := prefix_rights c e early a seen
    exact ⟨fun p h => env.held p (k.1 p h),fun p h => env.use p (k.2.1 p h),k.2.2⟩
  · exact rights e late a seen

end Crypto.Kzg.FrPow.RISCV64.Inverse.Interpolation
