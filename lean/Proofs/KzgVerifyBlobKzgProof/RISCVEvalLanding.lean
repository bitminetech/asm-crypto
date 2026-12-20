import Proofs.KzgEvaluate.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Kzg.QuotientInDomain (Generated)
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000


open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table fixedRegion constants)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
variable {base : Addr} {c : Caller base} {env : c.Environment} {m : Machine} {mem : Arm64.Memory}

structure Landing (c : Caller base) (env : c.Environment) (m : Machine) (mem : Arm64.Memory) : Prop where
  allowed : Allowed c (preludeTrace c.ctx)
  view : StateAgrees m {(callee c.ctx) with mem := mem}
  board : ScalarBoard m
  regs : ∀ i, i = 3#5 ∨ i = 4#5 → (callee c.ctx).reg i = c.cpu.reg i
  shared : ∀ p, (sc c.cpu).shared p → mem.cells p = c.cpu.mem.cells p
  owned : ∀ p, (sc c.cpu).exclusive p → mem.cells p = (callee c.ctx).mem.cells p

theorem Landing.fixed (e : Landing c env m mem) (p : Addr) (hp : (Context.mk c.cpu).imageCell p) :
    mem.cells p = c.cpu.mem.cells p := e.shared p (.inr (.inr (.inl hp)))

theorem Landing.exec (e : Landing c env m mem) (r : Region) (v : r.Valid)
    (cell : ∀ p, r.Contains p → (Context.mk c.cpu).imageCell p) :
    mem.canExec r.base r.bytes = c.cpu.mem.canExec r.base r.bytes :=
  canExec_cells_eq _ _ _ _ (fun j hj => e.fixed _ (cell _ (caller_region_contains_offset r v j hj)))

theorem Landing.domainExec (e : Landing c env m mem) :
    mem.canExec c.ctx.domain (Domain.Qualified.RISCV64.codeRegion c.ctx.domain).bytes = true :=
  (e.exec _ c.image.layout.codeValid (fun _ hp => .inl hp)).trans c.image.wrapperExec

theorem Landing.bitExec (e : Landing c env m mem) :
    mem.canExec (Domain.Qualified.RISCV64.reversalBase c.ctx.domain)
      (Domain.Qualified.RISCV64.reversalRegion c.ctx.domain).bytes = true :=
  (e.exec _ c.image.layout.reversalValid (fun _ hp => .inr (.inl hp))).trans c.image.reversalExec

theorem Landing.rootExec (e : Landing c env m mem) (r : RootsOfUnity.Qualified.RISCV64.Routine) :
    let code := RootsOfUnity.Qualified.RISCV64.codeArea (Domain.Qualified.RISCV64.rootsBase c.ctx.domain) r
    mem.canExec code.base code.bytes = true :=
  (e.exec _ (c.image.layout.rootCodeValid r) (fun _ hp => .inr (.inr (.inl ⟨r,hp⟩)))).trans (c.image.rootExec r)

theorem Landing.installed (e : Landing c env m mem) :
    Domain.Qualified.RISCV64.Invocation c.ctx.domain {(callee c.ctx) with mem := mem} := by
  have h := c.dispatch
  have im := c.image
  have bytes := im.loaded {(callee c.ctx) with mem := mem} e.fixed
  have read (p) (hp : (sc c.cpu).exclusive p) (grant : (callee c.ctx).mem.canRead p 1 = true) :
      mem.canRead p 1 = true := (DomainSerial.Flags.same (e.owned p hp)).read grant
  have write (p) (hp : (sc c.cpu).exclusive p) (grant : (callee c.ctx).mem.canWrite p 1 = true) :
      mem.canWrite p 1 = true := by
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,e.owned p hp] using grant
  have fixed : fixedRegion c.ctx.domain {(callee c.ctx) with mem := mem} = (Context.mk c.cpu).imageCell :=
    fixed_eq (Context.mk c.cpu) _
  have pool : constants c.ctx.domain {(callee c.ctx) with mem := mem} =
      constants (Context.mk c.cpu).domain c.cpu := constants_eq (Context.mk c.cpu) _
  have fr : frame {(callee c.ctx) with mem := mem} = frame (callee c.ctx) := rfl
  have tbl : table {(callee c.ctx) with mem := mem} = table (callee c.ctx) := rfl
  exact {
    pc := h.pc
    wrapperAlign := im.layout.wrapperAlign
    enoughStack := h.space.1
    stackAlign := h.space.2
    returnAlign := (congrArg (fun p : Addr => p.toNat % 2) h.ret).trans im.resume
    tableAlign := (congrArg (fun p : Addr => p.toNat % 8) h.first).trans h.active.ready.layout.aligned.2.2.1
    rootsAlign := im.layout.rootsAlign
    inputAlign := im.layout.inputAlign
    orderAlign := im.layout.orderAlign
    strideAlign := im.layout.strideAlign
    rootOrder := bytes.rootOrder
    reverseOrder := bytes.reverseOrder
    reverseStride := bytes.reverseStride
    tableValid := by rw [tbl,h.table_eq];exact h.active.ready.layout.valid.roots
    codeValid := im.layout.codeValid
    reversalValid := im.layout.reversalValid
    rootCodeValid := im.layout.rootCodeValid
    poolValid := by rw [pool];exact im.layout.poolValid
    stackTable := h.apart
    stackFixed := by rw [fixed];exact fun p hp hit => im.staticStack p hit (h.frame_in p hp)
    tableFixed := by rw [fixed];exact fun p hp hit => im.staticWork p hit (h.table_in p hp)
    stackRead := fun p hp => read p (.inl (h.frame_in p hp)) (h.active.ready.read p (.inr (h.frame_in p hp)))
    stackWrite := fun p hp => write p (.inl (h.frame_in p hp)) (h.active.ready.write p (.inl (h.frame_in p hp)))
    tableRead := fun p hp => read p (.inr (h.table_in p hp)) (h.active.ready.read p (.inl (.inr (h.table_in p hp))))
    tableWrite := fun p hp => write p (.inr (h.table_in p hp)) (h.active.ready.write p (.inr (h.table_in p hp)))
    poolRead := by
      rw [pool]
      exact fun r hr p hp => (DomainSerial.Flags.same (e.fixed p (.inr (.inr (.inr ⟨r,hr,hp⟩))))).read
        (im.poolRead r hr p hp)
    wrapperBytes := bytes.wrapperBytes
    reversalBytes := bytes.reversalBytes
    rootsBytes := bytes.rootsBytes
    wrapperExec := e.domainExec
    reversalExec := e.bitExec
    rootExec := e.rootExec
    exponentBytes := bytes.exponentBytes
    tableOne := bytes.tableOne
    powerOne := bytes.powerOne
    radix := bytes.radix
    modulus := bytes.modulus
    inverse := bytes.inverse
  }


noncomputable def Landing.call (e : Landing c env m mem) : Domain.Qualified.RISCV64.Call c.ctx.domain :=
  ⟨{(callee c.ctx) with mem := mem},e.installed⟩

noncomputable def Landing.ambient (e : Landing c env m mem) :
    Domain.Qualified.RISCV64.Environment c.ctx.domain e.call.cpu where
  schedule := {
    advance := fun i v => env.schedule.advance ((preludeTrace c.ctx).length + i) v
    preserves := fun i v p hp =>
      env.schedule.preserves ((preludeTrace c.ctx).length + i) v p (c.cover p hp) }
  event := fun i v => env.event ((preludeTrace c.ctx).length + i) v
  permitted i v := by
    have a := env.permitted ((preludeTrace c.ctx).length + i) v
    exact ⟨fun p hp => a.1 p (c.own p hp),fun p hp => a.2.1 p (c.cover p hp),
      fun p hp => a.2.2.1 p (c.cover p hp),fun p hp => a.2.2.2 p (c.cover p hp)⟩
  machine := m
  board := e.board
  initial := e.view
  parentPlacement := ⟨c.domainPlace.window,e.domainExec,c.domainPlace.packed⟩
  reversalPlacement := ⟨c.reversalPlace.window,e.bitExec,c.reversalPlace.packed⟩
  rootsPlacement r := ⟨(c.rootsPlace r).window,e.rootExec r,(c.rootsPlace r).packed⟩
  ram p hp := c.ram p (c.cover p hp)

structure Passage (e : Landing c env m mem) (es : Events) (t : CPU) : Prop where
  run : Domain.Qualified.RISCV64.Scheduled e.call e.ambient es t

variable {e : Landing c env m mem} {es : Events} {t s : CPU}

theorem Passage.allowed (v : Passage e es t) : Allowed c es := by
  intro i hi a ha
  have access := v.run.safe.2 i hi a ha
  exact ⟨fun p h => c.cover p (access.1 p h),fun p h => c.own p (access.2.1 p h),access.2.2⟩

theorem Landing.preserves (e : Landing c env m mem) (p : Addr) (h : (sc c.cpu).protected p) (i : Nat) (s : CPU) :
    (e.ambient.schedule.advance i s).cells p = s.mem.cells p :=
  (env.schedule.preserves ((preludeTrace c.ctx).length + i) s p h).symm

theorem Passage.shared (v : Passage e es t) (p : Addr) (hp : (sc c.cpu).shared p) :
    t.mem.cells p = c.cpu.mem.cells p := by
  have no : ¬(scope c.ctx.domain (callee c.ctx)).exclusive p :=
    fun hit => c.separate p (c.own p hit) hp
  exact (QuotientInDomain.RISCV64.DomainSerial.frame v.run p (e.preserves p (.inl hp)) no).trans (e.shared p hp)

theorem Passage.flags (v : Passage e es t) (p : Addr) (hp : (sc c.cpu).exclusive p) :
    DomainSerial.Flags p (callee c.ctx).mem t.mem :=
  (DomainSerial.Flags.same (e.owned p hp)).trans (DomainSerial.flags v.run p (e.preserves p (.inr hp)))

theorem Passage.agree (v : Passage e es t) (o : Origin c s) :
    BorrowAgreement (sc c.cpu).protected (overlay c s t) t := by
  refine ⟨rfl,rfl,?_⟩
  intro p hp
  by_cases hit : (scope c.ctx.domain (callee c.ctx)).exclusive p
  · exact overlay_in hit
  rw [overlay_out hit]
  rcases hp with shared|owned
  · exact (o.frame p (fun inside => c.separate p inside shared)).trans (v.shared p shared).symm
  · have a : t.mem.cells p = (callee c.ctx).mem.cells p :=
      (QuotientInDomain.RISCV64.DomainSerial.frame v.run p (e.preserves p (.inr owned)) hit).trans (e.owned p owned)
    rw [o.seen,owned_cells _ s p owned] at a
    exact a.symm

theorem Passage.transport (v : Passage e es t) (o : Origin c s) (p : Addr) :
    DomainSerial.Flags p (callee c.ctx).mem (shadow c s t).mem := by
  by_cases hp : (scope c.ctx.domain (callee c.ctx)).exclusive p
  · exact (v.flags p (c.own p hp)).trans (DomainSerial.Flags.same (shadow_in hp))
  · exact DomainSerial.Flags.same (o.stable p hp)

theorem Passage.active (v : Passage e es t) (o : Origin c s) : Active c.ctx (shadow c s t) := by
  have h := c.dispatch
  have a := h.preserved (o.stable (t := t))
  exact ⟨h.active.ready.transport (fun p => (v.transport o p).perm) (fun p => (v.transport o p).read)
    o.code a.frame,fun p hp => (a.saved p hp).trans (h.active.saved p hp)⟩

theorem Passage.returned (v : Passage e es t) (o : Origin c s) : ReturnedDomain c.ctx (shadow c s t) := by
  have h := c.dispatch
  have r := v.run.safe.1
  have roots : c.ctx.req.roots.base = (callee c.ctx).reg 10#5 := by
    rw [← h.table_eq]
    rfl
  have generated : Generated c.ctx.req.roots (view t) := by
    intro i j
    rw [roots]
    exact r.value i j
  have result : DomainResult c.ctx (shadow c s t) := by
    refine ⟨r.link.trans h.ret,trivial,⟨r.stack.trans h.stack,
      (r.saved 2).trans h.dest,(r.saved 4).trans h.point,(r.saved 3).trans h.poly,
      (r.saved 5).trans h.roots,(r.saved 6).trans h.factors,
      (r.saved 7).trans h.inverse⟩,Generated.keep (r := c.ctx.req) generated h.active.ready.layout.valid ?_⟩
    intro p hp
    exact shadow_in (c := c) (s := s) (t := t) (p := p) (.inr (by rw [h.table_eq];exact hp))
  exact ⟨result,v.active o,h.shared o.stable⟩

theorem Passage.site (v : Passage e es t) (r : Piece) (i : Nat)
    (hi : i < Crypto.Keccak256.byteLength ((images c.cpu.pc).bytes r) + 2) :
    t.mem.cells ((images c.cpu.pc).address r + BitVec.ofNat 64 i) =
      c.cpu.mem.cells ((images c.cpu.pc).address r + BitVec.ofNat 64 i) :=
  v.shared _ (.inl ⟨r,i,hi,rfl⟩)

theorem Passage.code (v : Passage e es t) : Loaded (images c.cpu.pc) t.mem := by
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (v.site r i (by omega)))).trans (c.code.bytes r i hi),?_⟩
  intro r i hi
  simpa only [Arm64.Memory.perm,v.site r i (by omega)] using c.code.readOnly r i hi

theorem Passage.initial_code (v : Passage e es t) (o : Origin c s) :
    Loaded (images c.cpu.pc) (overlay c s t).mem := by
  have cell (r : Piece) (i : Nat) (hi : i < Crypto.Keccak256.byteLength ((images c.cpu.pc).bytes r)) :=
    (v.agree o).memory _ (c.held _ ⟨r,i,by omega,rfl⟩)
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (cell r i hi))).trans (v.code.bytes r i hi),?_⟩
  intro r i hi
  simpa only [Arm64.Memory.perm,cell r i hi] using v.code.readOnly r i hi

theorem Passage.place (v : Passage e es t) (r : Piece) :
    ChunkCodePlacement ((images c.cpu.pc).bytes r) ((images c.cpu.pc).address r) t.mem :=
  ⟨(c.place r).window,(canExec_cells_eq _ _ _ _ (v.site r)).trans (c.place r).executable,(c.place r).packed⟩

theorem Passage.reg (v : Passage e es t) (i) (hi : i = 3#5 ∨ i = 4#5) :
    t.reg i = c.cpu.reg i := by
  have mem' : i ∈ ([3#5,4#5] : List (BitVec 5)) := by rcases hi with rfl|rfl <;> decide
  exact (v.run.safe.1.fixedRegisters i mem').trans (e.regs i hi)

theorem Passage.frame (_v : Passage e es t) (o : Origin c s) (p : Addr)
    (hp : ¬(sc c.cpu).exclusive p) : (overlay c s t).mem.cells p = c.cpu.mem.cells p :=
  (overlay_out (c := c) (s := s) (t := t) (p := p) (mt (c.own p) hp)).trans (o.frame p hp)

#print axioms Landing.fixed
#print axioms Landing.exec
#print axioms Landing.domainExec
#print axioms Landing.bitExec
#print axioms Landing.rootExec
#print axioms Landing.installed
#print axioms Passage.allowed
#print axioms Landing.preserves
#print axioms Passage.shared
#print axioms Passage.flags
#print axioms Passage.agree
#print axioms Passage.transport
#print axioms Passage.active
#print axioms Passage.returned
#print axioms Passage.site
#print axioms Passage.code
#print axioms Passage.initial_code
#print axioms Passage.place
#print axioms Passage.reg
#print axioms Passage.frame

end Crypto.Kzg.Evaluate.RISCV64
