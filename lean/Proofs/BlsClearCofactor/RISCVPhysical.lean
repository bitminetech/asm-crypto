import Proofs.BlsClearCofactor.RISCVPsiFrame
import Proofs.BlsClearCofactor.RISCVProgram

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

inductive Physical (entry : CPU) {scope : BorrowScope} (ctx : Ambient scope) :
    Nat → Machine → CPU → CPU → Trace → Machine → CPU → CPU → Prop where
  | arithmetic {i m s a e n t b} (serial : Replay (linkedAt entry) s e t)
      (scheduled : Scheduled (linkedAt entry) ctx.schedule i a e b)
      (retired : SailRun ctx.schedule i m a e n b) :
      Physical entry ctx i m s a e n t b
  | psi {base i m s a e n t b} (sub : Included (BlsPsi.RISCV64.scope base s) scope)
      (serial : BlsPsi.RISCV64.FullPath base s s e t)
      (retired : BlsPsi.RISCV64.SailPath (ctx.restrict sub)
        (BlsPsi.RISCV64.affineInverseBase base s) i m a e n b) :
      Physical entry ctx i m s a e n t b
  | psi2 {base i m s a e n t b} (sub : Included (BlsPsi2.RISCV64.scope base s) scope)
      (serial : BlsPsi2.RISCV64.FullPath base s s e t)
      (retired : BlsG2Affine.RISCV64.SailPath (ctx.restrict sub)
        (BlsPsi2.RISCV64.affineInverseBase base s) i m a e n b) :
      Physical entry ctx i m s a e n t b
  | append {i m s a e n t b f l u d}
      (left : Physical entry ctx i m s a e n t b)
      (right : Physical entry ctx (i+e.length) n t b f l u d) :
      Physical entry ctx i m s a (e ++ f) l u d

/-- The serial programs and permissions used to retire each cofactor segment.
    Keeping these proofs allows a caller to start on its own live board. -/
inductive Segments (entry : CPU) (scope : BorrowScope) : CPU → Trace → CPU → Prop where
  | arithmetic {s e t} (pr : Program scope entry s)
      (run : Replay (linkedAt entry) s e t) (rights : Permits scope e) :
      Segments entry scope s e t
  | psi {base} (c : BlsPsi.RISCV64.Caller base) {e t}
      (sub : Included (BlsPsi.RISCV64.scope base c.cpu) scope)
      (run : BlsPsi.RISCV64.Native (BlsPsi.RISCV64.clip c) (BlsPsi.RISCV64.clip c).cpu e
        (BlsFp6Mul.RISCV64.view (BlsPsi.RISCV64.scope base c.cpu) t))
      (raw : BlsPsi.RISCV64.FullPath base c.cpu c.cpu e t)
      (frame : ∀ p, ¬(BlsPsi.RISCV64.scope base c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p)
      (rights : Permits (BlsPsi.RISCV64.scope base c.cpu) e) :
      Segments entry scope c.cpu e t
  | psi2 {base} (c : BlsPsi2.RISCV64.Caller base) {e t}
      (sub : Included (BlsPsi2.RISCV64.scope base c.cpu) scope)
      (run : BlsPsi2.RISCV64.Native (BlsPsi2.RISCV64.clip c) (BlsPsi2.RISCV64.clip c).cpu e
        (BlsFp6Mul.RISCV64.view (BlsPsi2.RISCV64.scope base c.cpu) t))
      (raw : BlsPsi2.RISCV64.FullPath base c.cpu c.cpu e t)
      (frame : ∀ p, ¬(BlsPsi2.RISCV64.scope base c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p)
      (rights : Permits (BlsPsi2.RISCV64.scope base c.cpu) e) :
      Segments entry scope c.cpu e t
  | append {s t u e f} (head : Segments entry scope s e t) (tail : Segments entry scope t f u) :
      Segments entry scope s (e ++ f) u

structure Retired (entry : CPU) {scope : BorrowScope} (ctx : Ambient scope)
    (i : Nat) (m : Machine) (s a : CPU) (e : Trace) (n : Machine) (t b : CPU) : Prop where
  path : Physical entry ctx i m s a e n t b
  permitted : Permits scope e
  live : Live scope n t b
  stable : SystemRegistersAgree m n
  segments : Segments entry scope s e t

theorem Retired.append (left : Retired entry ctx tick m s a e m' t b)
    (right : Retired entry ctx (tick+e.length) m' t b f last u v) :
    Retired entry ctx tick m s a (e ++ f) last u v := by
  refine ⟨.append left.path right.path,?_,right.live,left.stable.trans right.stable,.append left.segments right.segments⟩
  intro row h
  exact (List.mem_append.mp h).elim (left.permitted row) (right.permitted row)

theorem arithmetic_retire (ctx : Ambient scope) (tick : Nat) (pr : Program scope entry s)
    (run : Replay (linkedAt entry) s e t) (rights : Permits scope e)
    (now : Live scope m s a) :
    ∃ n b, Retired entry ctx tick m s a e n t b := by
  obtain ⟨n,out,sched,sail,live,regs⟩ := walk ctx tick pr run rights now
  exact ⟨n,out,⟨.arithmetic run sched sail,rights,live,regs,.arithmetic pr run rights⟩⟩

theorem psi_retire (entry : CPU) (ctx : Ambient scope) (tick : Nat)
    {c : BlsPsi.RISCV64.Caller base}
    (sub : Included (BlsPsi.RISCV64.scope base c.cpu) scope)
    (run : BlsPsi.RISCV64.Native (BlsPsi.RISCV64.clip c) (BlsPsi.RISCV64.clip c).cpu e t)
    (rights : Permits (BlsPsi.RISCV64.scope base c.cpu) e)
    (now : Live scope m c.cpu a) :
    ∃ n b serial, Retired entry ctx tick m c.cpu a e n serial b ∧
      t = BlsFp6Mul.RISCV64.view (BlsPsi.RISCV64.scope base c.cpu) serial ∧
      ∀ p, ¬(BlsPsi.RISCV64.scope base c.cpu).exclusive p →
        serial.mem.cells p = c.cpu.mem.cells p := by
  let env : c.Environment := ⟨ctx.restrict sub,ctx.event,ctx.restricted_event sub,
    resumeRAM m c.cpu.mem,now.board.replaceRAM _,resume_entry now.agree now.state,
    fun p h => ctx.ram p (sub.protectedAt p h)⟩
  obtain ⟨n,b,serial,sail,h⟩ := BlsPsi.RISCV64.Native.retire_original (c := c)
    (serial := c.cpu) run env tick rfl (sub.restrict now.agree) now.board now.state
  refine ⟨n,b,serial,⟨.psi sub h.raw sail,sub.permissions rights,
    ⟨now.board.of_system h.stable,h.agrees,?_⟩,h.stable,
    .psi c sub (by rw [← h.clipped];exact run) h.raw h.frame rights⟩,h.clipped,h.frame⟩
  exact extend now.agree h.related h.frame
    (fun _ held away => psi_byte sail rights (ctx.fixed sub held) away)


theorem psi2_retire (entry : CPU) (ctx : Ambient scope) (tick : Nat)
    {c : BlsPsi2.RISCV64.Caller base}
    (sub : Included (BlsPsi2.RISCV64.scope base c.cpu) scope)
    (run : BlsPsi2.RISCV64.Native (BlsPsi2.RISCV64.clip c) (BlsPsi2.RISCV64.clip c).cpu e t)
    (rights : Permits (BlsPsi2.RISCV64.scope base c.cpu) e)
    (now : Live scope m c.cpu a) :
    ∃ n b serial, Retired entry ctx tick m c.cpu a e n serial b ∧
      t = BlsFp6Mul.RISCV64.view (BlsPsi2.RISCV64.scope base c.cpu) serial ∧
      ∀ p, ¬(BlsPsi2.RISCV64.scope base c.cpu).exclusive p →
        serial.mem.cells p = c.cpu.mem.cells p := by
  let env : c.Environment := ⟨ctx.restrict sub,ctx.event,ctx.restricted_event sub,
    resumeRAM m c.cpu.mem,now.board.replaceRAM _,resume_entry now.agree now.state,
    fun p h => ctx.ram p (sub.protectedAt p h)⟩
  obtain ⟨n,b,serial,sail,h⟩ := BlsPsi2.RISCV64.Native.retire (c := c)
    (serial := c.cpu) run env tick rfl (sub.restrict now.agree) now.board now.state
  refine ⟨n,b,serial,⟨.psi2 sub h.raw sail,sub.permissions rights,
    ⟨now.board.of_system h.stable,h.agrees,?_⟩,h.stable,
    .psi2 c sub (by rw [← h.clipped];exact run) h.raw h.frame rights⟩,h.clipped,h.frame⟩
  exact extend now.agree h.related h.frame
    (fun _ held away => affine_byte sail rights (ctx.fixed sub held) away)

#print axioms Retired.append
#print axioms arithmetic_retire
#print axioms psi_retire
#print axioms psi2_retire

end Crypto.BlsClearCofactor.RISCV64
