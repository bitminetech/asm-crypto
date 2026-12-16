import Proofs.KzgQuotientInDomain.RISCVScope

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)

set_option maxRecDepth 22000
set_option maxHeartbeats 600000


open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table fixedRegion constants)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
variable {base : Addr} {c : Caller base} {env : c.Environment} {m : Machine} {mem : Arm64.Memory}

theorem Entry.fixed (e : Entry c env m mem) (p : Addr) (hp : (Context.mk c.cpu).imageCell p) :
    mem.cells p = c.cpu.mem.cells p := e.shared p (.inr (.inr (.inl hp)))

theorem Entry.exec (e : Entry c env m mem) (r : Region) (v : r.Valid)
    (cell : ∀ p, r.Contains p → (Context.mk c.cpu).imageCell p) :
    mem.canExec r.base r.bytes = c.cpu.mem.canExec r.base r.bytes :=
  canExec_cells_eq _ _ _ _ (fun j hj => e.fixed _ (cell _ (caller_region_contains_offset r v j hj)))

theorem Entry.domainExec (e : Entry c env m mem) :
    mem.canExec c.ctx.domain (Domain.Qualified.RISCV64.codeRegion c.ctx.domain).bytes = true :=
  (e.exec _ c.image.layout.codeValid (fun _ hp => .inl hp)).trans c.image.wrapperExec

theorem Entry.bitExec (e : Entry c env m mem) :
    mem.canExec (Domain.Qualified.RISCV64.reversalBase c.ctx.domain)
      (Domain.Qualified.RISCV64.reversalRegion c.ctx.domain).bytes = true :=
  (e.exec _ c.image.layout.reversalValid (fun _ hp => .inr (.inl hp))).trans c.image.reversalExec

theorem Entry.rootExec (e : Entry c env m mem) (r : RootsOfUnity.Qualified.RISCV64.Routine) :
    let code := RootsOfUnity.Qualified.RISCV64.codeArea (Domain.Qualified.RISCV64.rootsBase c.ctx.domain) r
    mem.canExec code.base code.bytes = true :=
  (e.exec _ (c.image.layout.rootCodeValid r) (fun _ hp => .inr (.inr (.inl ⟨r,hp⟩)))).trans (c.image.rootExec r)

theorem Entry.installed (e : Entry c env m mem) :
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
    tableAlign := (congrArg (fun p : Addr => p.toNat % 8) h.first).trans h.active.ready.layout.aligned.2.2.2.1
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


noncomputable def Entry.call (e : Entry c env m mem) : Domain.Qualified.RISCV64.Call c.ctx.domain :=
  ⟨{(callee c.ctx) with mem := mem},e.installed⟩

noncomputable def Entry.ambient (e : Entry c env m mem) :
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
  board := c.board.of_system e.system
  initial := e.view
  parentPlacement := ⟨c.domainPlace.window,e.domainExec,c.domainPlace.packed⟩
  reversalPlacement := ⟨c.reversalPlace.window,e.bitExec,c.reversalPlace.packed⟩
  rootsPlacement r := ⟨(c.rootsPlace r).window,e.rootExec r,(c.rootsPlace r).packed⟩
  ram p hp := c.ram p (c.cover p hp)

end Crypto.Kzg.QuotientInDomain.RISCV64
