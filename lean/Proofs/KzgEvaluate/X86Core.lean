import Proofs.KzgEvaluate.X86PowerPair
import Proofs.KzgEvaluate.X86Finalize
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

variable {es fs gs hs js : List (Event)} {m n p q o : Cpu}


theorem Launch.powered (h : Launch c .power s u)
    (p : c.Path u es t) (r : ChildReturn u t)
    (e : FieldCall c.frame (temp c.frame) (view u) (view t) (Fr.powNat c.point 4096)) :
    Powered c s t (callEvents c.adx .power s ++ es) := by
  have path := h.path.append p
  have ans : FieldCall c.frame (temp c.frame) (view s) (view t) (Fr.powNat c.point 4096) :=
    ⟨e.result,fun p hp hq => (e.unchanged p hp hq).trans (h.store p hp)⟩
  have l := h.start.active.ready.layout
  have kept := Preserved.field l (i := 0) (by decide) .scale ans
  obtain ⟨run,pc⟩ := h.resume r (h.start.active.step path kept)
  exact ⟨path,ans,run,pc⟩

theorem LoadedLiteral.power_trace (h : LoadedLiteral c m s false fs)
    (g : LoadedLiteral d n t false fs) (same : Public c d) :
    callEvents c.adx .power s = callEvents d.adx .power t ∧
    (callEvents c.adx .power s).length ≤ 7 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  rw [same.adx]
  exact call_public _ _ pc sp h.running.live g.running.live

theorem power_pair (h : LoadedLiteral c m s false fs) (g : LoadedLiteral d n t false fs)
    (same : Public c d) (a : PowerInput c.req c.frame (view s) c.point)
    (b : PowerInput d.req d.frame (view t) d.point) :
    ∃ u v es, Powered c s u es ∧ Powered d t v es ∧ es.length ≤ 7 + powerCost := by
  have l := h.running.launch (k := .power) h.pc
  have r := g.running.launch (k := .power) g.pc
  obtain ⟨es,p,q,⟨ret,eff⟩,⟨ret',eff'⟩,len⟩ := linked_power_pair l r (l.powInput a) (r.powInput b) same
  obtain ⟨trace,bound⟩ := h.power_trace g same
  have right := r.powered q ret' eff'
  rw [← trace] at right
  refine ⟨_,_,_,l.powered p ret eff,right,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add bound len

def missCost (c : Context) := loopsCost c + 7 + (7 + powerCost) + finalCost

theorem miss_pair (h : Exhausted c s) (g : Exhausted d t) (same : Public c d)
    (point : c.point = d.point) :
    ∃ u v es, c.Path s es u ∧ d.Path t es v ∧ Resolved c u ∧ Resolved d v ∧ es.length ≤ missCost c := by
  obtain ⟨_,_,_,a,b,n₁⟩ := loops h.seed g.seed same point
  obtain ⟨_,_,_,j,k,n₂⟩ := literal_pair a.after.running b.after.running same false a.after.pc b.after.pc
  obtain ⟨_,_,_,l,r,n₃⟩ := power_pair j k same (a.input j) (b.input k)
  obtain ⟨u,v,es,p,q,x,y,n₄⟩ := final_ops h g same a b j k l r
  refine ⟨u,v,_,((a.path.append j.path).append l.path).append p,
    ((b.path.append k.path).append r.path).append q,x,y,?_⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n₁ n₂) n₃) n₄

def coreCost (c : Context) := 4096*64 + missCost c

theorem core_pair (h : ScanSeed c s) (g : ScanSeed d t) (same : Public c d)
    (point : c.point = d.point) :
    ∃ u v es, c.Path s es u ∧ d.Path t es v ∧ Resolved c u ∧ Resolved d v ∧ es.length ≤ coreCost c := by
  obtain ⟨m,n,_,p,q,out,len⟩ := search_pair h g same point
  rcases out with ready|⟨a,b⟩
  · exact ⟨m,n,_,p,q,ready.1,ready.2,len.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨u,v,_,l,r,x,y,count⟩ := miss_pair a b same point
    refine ⟨u,v,_,p.append l,q.append r,x,y,?_⟩
    rw [List.length_append]
    exact Nat.add_le_add len count

#print axioms core_pair
end Crypto.Kzg.Evaluate.X86_64
