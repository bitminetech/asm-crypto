import Proofs.KzgFft.X86Opening

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.BlsG1Mul.Standard.X86_64 (called callAt)
def reverseJump (c : Context) (s : Cpu) := called c.base 33 (reversalDelta c.adx) s
def reverseEvents (c : Context) (s : Cpu) : List Event :=
  [(s.rip,callAt 33 (reversalDelta c.adx),[⟨true,s.regs.get .rsp - 8#64,8⟩])]

def atReversal (c : Context) := reverseJump c (captured c)
def prefixEvents (c : Context) := entryEvents c ++ reverseEvents c (captured c)

structure Dispatched (c : Context) (s : Cpu) : Prop where
  opened : Opened c
  path : c.Path c.entry (prefixEvents c) s
  active : Active c s
  away : Outside c.frame.area (view c.entry) (view s)
  pc : s.rip = reversalBase c.adx c.base
  stack : s.regs.get .rsp = c.frame.low - 8#64
  ret : s.mem.readSize .q (s.regs.get .rsp) = c.base + 38#64
  live : Live s
  vals : s.regs.get .rbx = c.req.vals
  size : s.regs.get .rbp = BitVec.ofNat 64 c.req.n
  roots : s.regs.get .r12 = c.req.table
  flag : s.regs.get .r13 = if c.req.inverse then 1#64 else 0#64
  state : s.regs.get .rdi = c.req.vals
  count : s.regs.get .rsi = c.req.count
  stride : s.regs.get .rdx = strideAt c

theorem jump_result (c : Context) (u : Cpu) (pc : u.rip = c.base + 33#64) :
    let t := reverseJump c u

    t.rip = reversalBase c.adx c.base ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (c.base + 38#64) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp (config := {decide := true}) [reverseJump,called,reversalBase,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)

theorem Opened.dispatch (a : Opened c) (targets : CanonicalCalls c) : Dispatched c (atReversal c) := by
  have h := a.running
  have r := h.active.ready
  have i := a.init
  obtain ⟨pc,sp,mem,live,regs⟩ := jump_result c _ i.pc
  have path : c.Path (captured c) (reverseEvents c (captured c)) (atReversal c) := by
    refine Walk.main (child_call_replay (captured c) 33 (reversalDelta c.adx) i.pc h.live targets.reversal
      r.code r.rights (fragments c.adx).reversalCallOK ?_ (by decide) ?_)
    · cases c.adx <;> decide +kernel
    · rw [i.stack]
      rintro _ ⟨j,hj,rfl⟩
      have z := BatchInverse.Scratch.link r.layout.good (by change 8 ≤ 72;decide)
      exact r.write _ (.inl (z.area r.layout.good _
        (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)))
  have store : Outside c.frame.callee (view (captured c)) (view (atReversal c)) := by
    have z := BatchInverse.Scratch.link r.layout.good (by change 8 ≤ 72;decide)
    intro p hp
    unfold view atReversal
    rw [mem,i.stack,Crypto.X86_64.byteView_write64]
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
      (Crypto.ARM64.Imported.caller_outside_delta _ z.valid p (fun hit => hp (z.inside p hit)))
  have sep := r.layout.good.isolated
  have active := h.active.step path (Preserved.stack store sep.1 sep.2.2.2)
  have out := a.away.trans (store.widen sep.1)
  have ret : (atReversal c).mem.readSize .q ((atReversal c).regs.get .rsp) = c.base + 38#64 := by
    unfold atReversal
    rw [mem,sp,Crypto.X86_64.read64_write64]
  exact ⟨a,a.path.append path,active,out,pc,sp.trans (congrArg (· - 8#64) i.stack),ret,live.trans h.live,
    (regs .rbx (by decide)).trans h.regs.vals,
    (regs .rbp (by decide)).trans h.regs.size,
    (regs .r12 (by decide)).trans h.regs.roots,
    (regs .r13 (by decide)).trans h.regs.flag,
    (regs .rdi (by decide)).trans i.state,
    (regs .rsi (by decide)).trans i.count,
    (regs .rdx (by decide)).trans i.stride⟩

#print axioms Opened.dispatch
end Crypto.Kzg.Fft.X86_64
