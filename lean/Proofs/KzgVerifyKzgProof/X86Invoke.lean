import Proofs.KzgVerifyKzgProof.X86Launch
import Proofs.KzgVerifyKzgProof.X86Branch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

theorem AtCall.authority (p : Entry l v base fast auth a) (h : AtCall l v base a s c) :
    PermittedAccesses auth s (call c fast) (callPush s) := by
  constructor
  · rintro _ ⟨j,hj,rfl⟩
    change j < 5 at hj
    change canonical (s.rip + BitVec.ofNat 64 j) = true ∧ auth.executable (s.rip + BitVec.ofNat 64 j)
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    have fit : callPC c + 5 ≤ byteLength (instructions fast) := by
      cases c <;> cases fast <;> decide +kernel
    exact p.code.code _ (by omega)
  · intro a hit pnt inside
    have eq := List.mem_singleton.mp hit
    subst a
    rw [h.regs.sp] at inside
    exact p.push pnt inside


structure Same (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp

structure Rights (l : Layout) (v : Input) (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  entry : Entry l v base fast auth a
  argument : ArgumentRead auth a
  targets : Targets base fast
  branches : Branches base

theorem AtCall.paired (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : AtCall l v base a s c) (g : AtCall l v base b t c) (same : Same a b) :
    ∃ e, List.length e = 1 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (entered c fast s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (entered c fast t) := by

  have left := Wrapper.call_replay fast c s h.pc (p.image _ h.step.trail.toEffect) h.regs.live (h.authority p)
  have right := Wrapper.call_replay fast c t g.pc (q.image _ g.step.trail.toEffect) g.regs.live (g.authority q)
  have eq : callPush s = callPush t := by
    rw [callPush,callPush,h.regs.sp,g.regs.sp];simp only [stack,Stack.body,same.sp]
  rw [eq,h.pc] at left
  rw [g.pc] at right
  exact ⟨_,rfl,left,right⟩

theorem Before.paired (p : Rights l v base fast auth a) (q : Rights l v base fast right b)
    (same : Same a b) (h : Before l v base a s c) (g : Before l v base b t c) :
    ∃ e x y, List.length e ≤ 6 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e x ∧
      LinkedReplay (profileWrapperFamily fast base) right t e y ∧
      Launched l v base fast a x c ∧ Launched l v base fast b y c := by
  obtain ⟨e,u,left,right⟩ := h.args_pair p.entry q.entry g same.sp p.argument q.argument
  have x := h.arrange p.entry
  have y := g.arrange q.entry
  obtain ⟨f,n,i,j⟩ := x.paired p.entry q.entry y same
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,
    x.launch p.entry p.targets,y.launch q.entry q.targets⟩

#print axioms AtCall.authority
#print axioms AtCall.paired
#print axioms Before.paired

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
