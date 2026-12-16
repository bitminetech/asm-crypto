import Proofs.KzgFft.X86Admission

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

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (Invocation codeRegion inputRegion)

open Crypto.KzgBitReversal.X86_64 (NativeResult)
variable {es : List (Event)}

structure StageEntry (c : Context) (s : Cpu) : Prop where
  running : Running c s
  pc : s.rip = c.base + 38#64
  data : Represents (cells c.req.state (view s))
    (permute (values c.req.state (view c.entry) (2^c.req.k)))

theorem Dispatched.resume (a : Dispatched c s) (r : ReversalImage c) (path : c.Path s es t)
    (ans : NativeResult (a.invocation r) t) : StageEntry c t := by
  have l := a.active.ready.layout
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := c.req.k) (stride := 32)
    (s.regs.get .rdi) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.regs.get .rdi) (view s).read8) at eq
  rw [a.state] at eq
  have rev : Reversed c.req.state (view s) (view t) c.req.k := eq
  have data := rev.rep (l.before a.away a.opened.inputs)
  have keep : Preserved c.req c.frame (view s) (view t) := by
    apply Preserved.external (a := c.req.state) l _ (fun _ hp => hp)
    intro p hf hx
    rw [← a.arena_eq] at hx
    simpa [view,byteView,Arm64.Memory.ofFn,Dispatched.invocation] using ans.outside p (fun e => e.elim hx (fun z => hf (a.revScratch.inside p z)))
  have active := a.active.step path keep
  have sp : t.regs.get .rsp = c.frame.low := by
    change t.regs.get .rsp = _
    exact ans.abi.stack.trans ((congrArg (· + 8#64) a.stack).trans (BitVec.sub_add_cancel _ _))
  have g := a.opened.running
  refine ⟨⟨active,⟨sp,?_,?_,?_,?_⟩,ans.abi.live,g.target,g.resume⟩,ans.abi.link.trans a.ret,data⟩
  · exact (ans.abi.saved 0).trans a.vals
  · exact (ans.abi.saved 1).trans a.size
  · exact (ans.abi.saved 2).trans a.roots
  · exact (ans.abi.saved 3).trans a.flag

theorem prefix_public {d : Context} (same : Public c d) (h : Ready c c.entry) (k : Ready d d.entry)
    (lc : Live c.entry) (ld : Live d.entry) (a : Opened c) (b : Opened d) :
    prefixEvents c = prefixEvents d ∧ (prefixEvents c).length ≤ 25 := by
  obtain ⟨eq,cost⟩ := entry_public same h k lc ld
  have pc : (captured c).rip = (captured d).rip := by rw [a.init.pc,b.init.pc,same.base]
  have sp : (captured c).regs.get .rsp = (captured d).regs.get .rsp := by rw [a.init.stack,b.init.stack,same.stack]
  rw [prefixEvents,prefixEvents,List.length_append]
  constructor
  · rw [eq]
    rw [reverseEvents,reverseEvents,pc,sp,same.adx]
  · exact Nat.add_le_add_right cost 1

#print axioms Dispatched.resume
#print axioms prefix_public
end Crypto.Kzg.Fft.X86_64
