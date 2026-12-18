import Proofs.BlsAggregate.X86Iteration
import Proofs.BlsAggregate.X86ExitPath
import Proofs.BlsAggregate.X86Exit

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

structure PublishResources (o : Cpu) (a : Authority)  : Prop extends LoopResources o a where
  finish : canonical (o.rip + 438#64) = true
  encodedCode : ∀ {s p}, Encoded o p s → loaded instructions o.rip s
  normal : hasADX = false → ∀ {s p}, Encoding o p s →
    ∃ c : BlsG2Compress.X86_64.Invocation (Child.compress.receiver o.rip), c.cpu = s ∧ Subset c.authority a
  accelerated : hasADX = true → ∀ {s p}, Encoding o p s →
    ∃ c : BlsG2Compress.X86_64.ADX.Invocation (Child.compress.receiver o.rip), c.cpu = s ∧ Subset c.authority a

def compressionBound (fast : Bool) : Nat :=
  if fast then BlsG2Compress.X86_64.ADX.instructionBound else BlsG2Compress.X86_64.instructionBound

def publishBound := 3 + compressionBound hasADX + 2

variable {o b s t u : Cpu} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {a d : Authority}

theorem encoded_pair (same : Public o b) (A : PublishResources o a) (B : PublishResources b d)
    (ha : Encoding o p s) (hb : Encoding b p t) :
    ∃ e x y, Path hasADX o.rip a s e x ∧ Path hasADX b.rip d t e y ∧
      e.length ≤ compressionBound hasADX ∧ Encoded o p x ∧ Encoded b p y := by
  cases prof : hasADX with
  | false =>
    obtain ⟨left,ea,fa⟩ := A.normal prof ha
    have other : ∃ c : BlsG2Compress.X86_64.Invocation (Child.compress.receiver o.rip),
        c.cpu = t ∧ Subset c.authority d := by rw [same.pc];exact B.normal prof hb
    obtain ⟨right,eb,fb⟩ := other
    rw [← ea] at ha ⊢
    rw [← eb] at hb ⊢
    obtain ⟨m,n,x,y,e,f,k,ax,bx,hx,hy⟩ := compress_children (a := left) (b := right)
      A.placed B.placed same.pc same.stack same.layout same.dest ha hb
    have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,same.stack]
    have pub : BlsG2Compress.X86_64.SamePublic left.cpu right.cpu := by
      constructor
      · exact ha.stack.trans ((congrArg (fun z : Stack => z.low - 8#64) eq).trans hb.stack.symm)
      · change left.cpu.regs.get .rdi = right.cpu.regs.get .rdi
        rw [ha.source,hb.source,eq,same.layout]
      · exact ha.dest.trans (same.dest.trans hb.dest.symm)
      · exact ha.link.trans ((congrArg (fun base => base + 419#64) same.pc).trans hb.link.symm)
    have eqTrace := BlsG2Compress.X86_64.affine_trace_same left right pub
    have run := encoding_run fb bx
    rw [← eqTrace] at run
    refine ⟨_,x,y,encoding_run fa ax,?_,k,hx,hy⟩
    rw [← same.pc];exact run
  | true =>
    obtain ⟨left,ea,fa⟩ := A.accelerated prof ha
    have other : ∃ c : BlsG2Compress.X86_64.ADX.Invocation (Child.compress.receiver o.rip),
        c.cpu = t ∧ Subset c.authority d := by rw [same.pc];exact B.accelerated prof hb
    obtain ⟨right,eb,fb⟩ := other
    rw [← ea] at ha ⊢
    rw [← eb] at hb ⊢
    obtain ⟨m,n,x,y,e,f,k,ax,bx,hx,hy⟩ := compress_children_adx (a := left) (b := right)
      A.placed B.placed same.pc same.stack same.layout same.dest ha hb
    have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,same.stack]
    have pub : BlsG2Compress.X86_64.ADX.SamePublic left.cpu right.cpu := by
      constructor
      · exact ha.stack.trans ((congrArg (fun z : Stack => z.low - 8#64) eq).trans hb.stack.symm)
      · change left.cpu.regs.get .rdi = right.cpu.regs.get .rdi
        rw [ha.source,hb.source,eq,same.layout]
      · exact ha.dest.trans (same.dest.trans hb.dest.symm)
      · exact ha.link.trans ((congrArg (fun base => base + 419#64) same.pc).trans hb.link.symm)
    have eqTrace := BlsG2Compress.X86_64.ADX.affine_trace_same left right pub
    have run := encoding_runADX fb bx
    rw [← eqTrace] at run
    refine ⟨_,x,y,encoding_runADX fa ax,?_,k,hx,hy⟩
    rw [← same.pc];exact run

theorem compress_pair (same : Public o b) (A : PublishResources o a) (B : PublishResources b d)
    (l : Compressing o p s) (r : Compressing b p t) :
    ∃ e x y, Path hasADX o.rip a s e x ∧ Path hasADX b.rip d t e y ∧
      e.length ≤ 3 + compressionBound hasADX ∧ Encoded o p x ∧ Encoded b p y := by
  have pa := compress_path o.rip s _ l.position.pc l.position.live (A.target .compress)
    (A.code l.acc.stable) A.auth (A.push l.position.regs.stack)
  have ha := l.enter A.placed
  have pb := compress_path b.rip t _ r.position.pc r.position.live (B.target .compress)
    (B.code r.acc.stable) B.auth (B.push r.position.regs.stack)
  have hb := r.enter B.placed
  obtain ⟨e,x,y,ax,bx,n,hx,hy⟩ := encoded_pair same A B ha hb
  have rp := r.position
  rw [← same.layout] at rp
  obtain ⟨pc,sp⟩ := same.positions l.position rp
  obtain ⟨args,len⟩ := compress_public s t l.position.live r.position.live pc sp
  rw [← args] at pb
  refine ⟨_,x,y,.join (.parent pa) ax,.join (.parent pb) bx,?_,hx,hy⟩
  rw [List.length_append,len];exact Nat.add_le_add_left n _

#print axioms encoded_pair
#print axioms compress_pair

end Crypto.BlsAggregate.X86_64
