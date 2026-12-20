import Proofs.BlsFastAggregateVerifyCached.X86Invoke
import Proofs.BlsFastAggregateVerifyCached.Pushed

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

variable {site : CallSite}

theorem call_frame (v : Space l (stack a) msg dst)
    (h : Entered site base fast s t) (sp : s.regs.get .rsp = (stack a).body) :
    Pushed (stack a) (memory s) (memory t) := by

  refine ⟨BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_⟩
  intro p away
  rw [memory,memory,h.memory,sp,Crypto.X86_64.byteView_write64]
  apply Crypto.ARM64.Imported.write64_cells_outside
  exact Crypto.ARM64.Imported.caller_outside_delta _ (Stack.link_valid v.room) p away

theorem call_stack (h : Entered site base fast s t) (sp : s.regs.get .rsp = (stack a).body) :
    t.regs.get .rsp = (stack a).child := by
  rw [h.stack,sp]
  rfl

variable (h : CallAccess l msg dst base fast auth a)


include h in
theorem CallAccess.called (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none) :
    Entered site base fast s (calling fast base site s) :=
  entered_effect site base fast s pc live (h.canonicalTarget site)

#print axioms call_frame
#print axioms call_stack
#print axioms CallAccess.called

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
