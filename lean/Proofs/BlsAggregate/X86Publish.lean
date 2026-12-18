import Proofs.BlsAggregate.X86Encoding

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

open Crypto.ChaCha20.X86_64 (execute)

theorem publish_pair (same : Public o b) (A : PublishResources o a) (B : PublishResources b d)
    (left : entries o = k::tail) (right : entries b = k::tail)
    (l : (model o a).done (loop G1.zero (k::tail)) s)
    (r : (model b d).done (loop G1.zero (k::tail)) t) :
    ∃ e x y, Path hasADX o.rip a s e x ∧ Path hasADX b.rip d t e y ∧
      e.length ≤ publishBound ∧ Exit o x ∧ Exit b y := by
  cases h : loop G1.zero (k::tail) with
  | error err =>
    rw [h] at l r
    change Rejected o s at l
    change Rejected b t at r
    have pa := invalid_path _ _ _ l.pc l.live (A.code l.stable) A.auth
    have pb := invalid_path _ _ _ r.pc r.live (B.code r.stable) B.auth
    have eq : parentTrace invalidSignature s = parentTrace invalidSignature t := by
      rw [invalid_events,invalid_events,l.pc,r.pc,same.pc]
    rw [← eq] at pb
    refine ⟨_,_,_,.parent pa,.parent pb,?_,invalid_exit A.placed l left h,invalid_exit B.placed r right h⟩
    rw [invalid_events,List.length_singleton]
    exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  | ok q =>
    rw [h] at l r
    obtain ⟨e,x,y,ax,bx,n,hx,hy⟩ := compress_pair (p := q) same A B l r
    have ta : canonical (x.rip + 19#64) = true := by rw [hx.pc,BitVec.add_assoc];exact A.finish
    have tb : canonical (y.rip + 19#64) = true := by rw [hy.pc,BitVec.add_assoc];exact B.finish
    have pa := success_path _ _ _ hx.pc hx.live ta (A.encodedCode hx) A.auth
    have pb := success_path _ _ _ hy.pc hy.live tb (B.encodedCode hy) B.auth
    have eq : parentTrace success x = parentTrace success y := by
      rw [success_events x hx.live,success_events y hy.live,hx.pc,hy.pc,same.pc]
    rw [← eq] at pb
    refine ⟨_,_,_,.join ax (.parent pa),.join bx (.parent pb),?_,
      success_exit A.placed hx left h ta,success_exit B.placed hy right h tb⟩
    rw [List.length_append,success_events x hx.live]
    exact Nat.add_le_add_right n 2

#print axioms publish_pair

end Crypto.BlsAggregate.X86_64
