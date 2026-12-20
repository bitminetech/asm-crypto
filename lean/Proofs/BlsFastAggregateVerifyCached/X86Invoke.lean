import Proofs.BlsFastAggregateVerifyCached.X86HitPair
import Proofs.BlsFastAggregateVerifyCached.X86ArgumentReplay
import Proofs.BlsFastAggregateVerifyCached.Answer
import Proofs.BlsFastAggregateVerifyCached.Protection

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

structure CallAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop
    extends CompareAccess l msg dst base fast auth a where
  canonicalTarget : ∀ site : CallSite, canonical (site.target fast base) = true
  readMessage : Granted auth (rd (word a 288))
  readSignature : Granted auth (rd (word a 296))
  readOutput : Granted auth (rd (word a 304))

variable (h : CallAccess l msg dst base fast auth a)

include h in
theorem CallAccess.argument_grants (site : CallSite) (sp : s.regs.get .rsp = (stack a).body) :
    CallRights site auth s := by
  intro d member
  cases site <;> simp [spillRows,sp] at member
  rcases member with rfl|rfl|rfl
  · exact h.readMessage
  · exact h.readSignature
  · exact h.readOutput

include h in
theorem CallAccess.permission (site : CallSite) (pc : s.rip = base+BitVec.ofNat 64 site.start)
    (live : s.ms = none) (sp : s.regs.get .rsp = (stack a).body) :
    CanInvoke fast site auth s := by
  have r := arguments_effect site s live
  constructor
  · rintro _ ⟨j,hj,rfl⟩
    change j < 5 at hj
    rw [r.at_call pc,BitVec.add_assoc,← BitVec.ofNat_add]
    apply h.entry.code.code
    have bound : site.offset + 5 ≤ Crypto.Keccak256.byteLength (bytes fast) := by
      cases site <;> cases fast <;> decide +kernel
    omega
  · intro d hd
    rw [callPush,r.stack,sp] at hd
    obtain rfl := List.mem_singleton.mp hd
    exact h.entry.push

def calling (fast : Bool) (_base : Val) (site : CallSite) (s : Cpu) := entered fast site s

include h in
theorem CallAccess.pair (q : CallAccess l msg dst base fast right b)
    (site : CallSite)
    (lhs : Effect l (stack a) (memory a) (memory s))
    (rhs : Effect l (stack b) (memory b) (memory t))
    (ps : s.rip = base+BitVec.ofNat 64 site.start)
    (pt : t.rip = base+BitVec.ofNat 64 site.start)
    (ls : s.ms = none) (lt : t.ms = none)
    (stackS : s.regs.get .rsp = (stack a).body) (stackT : t.regs.get .rsp = (stack b).body)
    (same : a.regs.get .rsp = b.regs.get .rsp)
    : ∃ e, List.length e = site.arguments.length + 1 ∧
        Traverse fast base auth s e (calling fast base site s) ∧
        Traverse fast base right t e (calling fast base site t) := by
  have is := h.entry.image s lhs
  have it := q.entry.image t rhs
  have sameSP : s.regs.get .rsp = t.regs.get .rsp := by
    rw [stackS,stackT]
    simp only [BlsMillerLoop.Stack.body,stack,same]
  obtain ⟨e,p,r,n⟩ := invoke_paired site ps pt ls lt sameSP is it h.entry.code q.entry.code
    (h.argument_grants site stackS) (q.argument_grants site stackT)
    (h.permission site ps ls stackS) (q.permission site pt lt stackT)
  exact ⟨_,n,.wrapper p,.wrapper r⟩

#print axioms CallAccess.argument_grants
#print axioms CallAccess.permission
#print axioms CallAccess.pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
