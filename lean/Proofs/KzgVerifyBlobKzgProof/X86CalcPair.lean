import Proofs.KzgVerifyBlobKzgProof.X86CalcLaunch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper.Follow
variable {c : Calculation}
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

theorem AtCalc.authority (p : Entry l v base fast auth a) (h : AtCalc l v base a s c) :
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


theorem AtCalc.paired (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : AtCalc l v base a s c) (g : AtCalc l v base b t c) (same : Same a b) :
    ∃ e, List.length e = 1 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (calcEntered c fast s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (calcEntered c fast t) := by

  have left := Wrapper.Follow.call_replay fast c s h.pc (p.image _ h.step.trail.toEffect) h.regs.live (h.authority p)
  have right := Wrapper.Follow.call_replay fast c t g.pc (q.image _ g.step.trail.toEffect) g.regs.live (g.authority q)
  have eq : callPush s = callPush t := by
    rw [callPush,callPush,h.regs.sp,g.regs.sp];simp only [stack,Stack.body,same.sp]
  rw [eq,h.pc] at left
  rw [g.pc] at right
  exact ⟨_,rfl,left,right⟩


structure CalcGrants (l : Layout) (v : Input) (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  rights : Rights l v base fast auth a
  targets : CalcTargets base fast
  write : ∀ p, Crypto.X86_64.DataByte ⟨true,l.temp.base,8⟩ p → canonical p = true ∧ auth.writable p

theorem Calculate.args (p : CalcGrants l v base fast auth a) (h : Calculate l v base a s c) :
    LinkedReplay (profileWrapperFamily fast base) auth s (calcLog c s) (arranged c s) := by
  apply calc_linked c h.pc h.regs.live (p.rights.entry.image _ h.step.trail.toEffect) p.rights.entry.code
  rw [h.temp]
  exact p.write

theorem Calculate.paired (p : CalcGrants l v base fast auth a) (q : CalcGrants l v base fast right b)
    (same : Same a b) (h : Calculate l v base a s c) (g : Calculate l v base b t c) :
    ∃ e x y, List.length e ≤ 10 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e x ∧
      LinkedReplay (profileWrapperFamily fast base) right t e y ∧
      CalcLaunch l v base fast a x c ∧ CalcLaunch l v base fast b y c := by
  have eq : calcLog c s = calcLog c t := by
    cases c <;> simp only [calcLog,h.pc,g.pc,h.temp,g.temp]
  have left := h.args p
  have right := g.args q
  rw [← eq] at right
  have u : (calcLog c s).length ≤ 9 := by cases c <;> exact Nat.le_of_ble_eq_true rfl
  have x := h.atCalc p.rights.entry
  have y := g.atCalc q.rights.entry
  obtain ⟨f,n,i,j⟩ := x.paired p.rights.entry q.rights.entry y same
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,
    x.launch p.rights.entry p.targets,y.launch q.rights.entry q.targets⟩

#print axioms AtCalc.authority
#print axioms AtCalc.paired
#print axioms Calculate.args
#print axioms Calculate.paired

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
