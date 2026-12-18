import Proofs.BlsAggregate.X86Loop

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

variable {o b s t u : Cpu} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {a d : Authority}

theorem Added.progress (v : Placed o) (a : Added o i p s)
    (cur : (header o).Cursor (byteView o.mem) i k tail) (target : canonical (o.rip + 354#64) = true)
    (auth : Authority) : (model o auth).atIndex (i+1) tail p (rotate s) := by
  have next := a.next v cur target
  cases tail <;> exact next

theorem sum_pair (same : Public o b) (A : LoopResources o a) (B : LoopResources b d)
    (l : Adding o i p q s) (r : Adding b i p q t)
    (ca : (header o).Cursor (byteView o.mem) i k tail) (cb : (header b).Cursor (byteView b.mem) i k tail) :
    ∃ e x y, Path hasADX o.rip a s e x ∧ Path hasADX b.rip d t e y ∧
      e.length ≤ sumBound ∧ (model o a).atIndex (i+1) tail (G1.add p q) x ∧
      (model b d).atIndex (i+1) tail (G1.add p q) y := by
  have pa := add_path o.rip s _ l.position.pc l.position.live (A.target .add)
    (A.code l.data.acc.stable) A.auth (A.push l.position.regs.stack)
  have ha := l.enter A.placed
  have pb := add_path b.rip t _ r.position.pc r.position.live (B.target .add)
    (B.code r.data.acc.stable) B.auth (B.push r.position.regs.stack)
  have hb := r.enter B.placed
  obtain ⟨left,ea,fa⟩ := A.add ha
  have other : ∃ c : BlsG2Add.X86_64.Invocation (Child.add.receiver o.rip),
      c.cpu = addEntry b.rip t ∧ Subset c.authority d := by
    rw [same.pc];exact B.add hb
  obtain ⟨right,eb,fb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := add_children (a := left) (b := right)
    A.placed B.placed same.pc same.stack ha hb
  have ga := rotation_path o.rip x a hx.position.pc hx.position.live A.repeatPC (A.code hx.acc.stable) A.auth
  have gb := rotation_path b.rip y d hy.position.pc hy.position.live B.repeatPC (B.code hy.acc.stable) B.auth
  obtain ⟨pc,sp⟩ := same.positions l.position r.position
  obtain ⟨args,len⟩ := add_public s t l.position.live r.position.live pc sp
  obtain ⟨back,m⟩ := rotation_public x y (same.positions hx.position hy.position).1 hx.position.live hy.position.live
  rw [← args] at pb
  rw [← back] at gb
  have xa := addition_run (c := left) ha.entry fa ax
  have xb := addition_run (c := right) (hb.entry.trans (congrArg Child.add.receiver same.pc.symm)) fb bx
  have rb : Path hasADX b.rip d right.cpu e y := by rw [← same.pc];exact xb
  refine ⟨_,_,_,.join (.join (.parent pa) xa) (.parent ga),.join (.join (.parent pb) rb) (.parent gb),?_,
    hx.progress A.placed ca A.repeatPC a,hy.progress B.placed cb B.repeatPC d⟩
  rw [List.length_append,List.length_append,len,m,n]
  exact Nat.le_refl _

theorem iteration (same : Public o b) (A : LoopResources o a) (B : LoopResources b d) :
    (model o a).PairedRound (model b d) roundBound := by
  intro i k tail p s t left right
  change RoundReady o i (k::tail) p s at left
  change RoundReady b i (k::tail) p t at right
  obtain ⟨e,x,y,pa,pb,n,v,w⟩ := parsed_pair same A B left right
  cases key : G2.uncompress k with
  | error err =>
    refine ⟨e,_,_,pa,pb,Nat.le_trans n (Nat.le_add_right _ _),?_,?_⟩
    · rw [LoopModel.after,key];exact v.rejected key A.reject
    · rw [LoopModel.after,key];exact w.rejected key B.reject
  | ok q =>
    obtain ⟨f,z,j,ga,gb,m,fa,fb⟩ := sum_pair same A B (v.adding key A.reject) (w.adding key B.reject)
      (k := k) (tail := tail) ⟨left.suffix⟩ ⟨right.suffix⟩
    refine ⟨_,z,j,pa.append ga,pb.append gb,?_,?_,?_⟩
    · rw [List.length_append];exact Nat.add_le_add n m
    · rw [LoopModel.after,key];exact fa
    · rw [LoopModel.after,key];exact fb

theorem aggregate (same : Public o b) (A : LoopResources o a) (B : LoopResources b d)
    (l : RoundReady o 0 (k::tail) G1.zero s) (r : RoundReady b 0 (k::tail) G1.zero t) :
    ∃ e x y, Path hasADX o.rip a s e x ∧ Path hasADX b.rip d t e y ∧
      e.length ≤ (k::tail).length * roundBound ∧
      (model o a).done (loop G1.zero (k::tail)) x ∧ (model b d).done (loop G1.zero (k::tail)) y :=
  LoopModel.nonempty (model o a) (model b d) (iteration same A B) k tail l r

#print axioms Added.progress
#print axioms sum_pair
#print axioms iteration
#print axioms aggregate

end Crypto.BlsAggregate.X86_64
