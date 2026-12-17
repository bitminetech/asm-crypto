import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ValidationRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

namespace DigestArgs

theorem checked (ctx : IndexMark.Context base b stk fixed s)
    (h : Working s b q q.m) (pc : Located base .hashArgs s) :
    ctx.Checked (trace base (s.regs.get .rsp) b q) (Block.hashArgs.eval s) := by
  have obs := observed h
  unfold Located at pc
  rw [pc] at obs
  rw [trace,← obs]
  exact ctx.block pc (data ctx h) (hashArgs_effect s h.live).live

def before (base sp : Address) (b : Buffers) (q : Request) :=
  record (trace base sp b q) ++ record (CallSite.hash.events base sp)

theorem before_bound (base sp : Address) (b : Buffers) (q : Request) :
    (before base sp b q).length ≤ 18 := by
  change 9 ≤ 18
  decide

structure Sent (r : Runtime base b q fixed adx auth) (entries : Array CellChallenge.Entry) (tick : Nat)
    (x y : Point) (v : Cpu) : Prop where
  path : Route r tick x (before base r.top b q) y
  pending : DigestArgs base b q entries v
  incoming : Available r y
  launch : Launch r.start v y.cpu .hash base
  held : HeldFrame r.start b x.cpu y.cpu

theorem send (a : Active r x) (h : Working x.cpu b q q.m)
    (tr : Transcript b q entries) (pc : Located base .hashArgs x.cpu)
    (count : x.cpu.regs.get .rax = BitVec.ofNat 64 q.n) (tick : Nat) :
    ∃ y v, Sent r entries tick x y v := by
  have proof := checked a.context h pc
  obtain ⟨args,level,frame⟩ := serial r.entry h tr pc count proof.path.keeps_platform
  obtain ⟨z,path,ok,same⟩ := a.execute tick proof level (hashArgs_effect x.cpu h.live).live
  rw [a.level] at path
  have pending := same.digestArgs args
  obtain ⟨y,v,call,avail,c,launch⟩ :=
    ok.dispatch (tick + (record (trace base r.top b q)).length) pending.pc
  exact ⟨y,v,.join (.items (.wrap path)) (.items (.wrap call)),
    c.digestArgs pending,avail,launch,
    ((frame.trans (same.held r.entry)).trans (c.held r.entry)).trans
      (launch.held r.entry (call.platform.trans c.platform.symm))⟩

#print axioms checked
#print axioms send
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
