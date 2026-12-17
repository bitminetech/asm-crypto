import Proofs.BlsG2Uncompress.X86RootBranch
import Proofs.BlsFp2SignBit.X86StandardEqual
import Proofs.BlsFp2SignBit.X86ADXEqual

set_option maxRecDepth 25000
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

def signInput (s : Cpu) := (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes

def signValue (y : Element) := BlsFp2SignBit.reference y.c0 y.c1

def SignImage (fast : Bool) : Type :=
  if fast then Crypto.BlsFp2SignBit.X86_64.ADX.Image else Crypto.BlsFp2SignBit.X86_64.StandardCall.Image

def signFamily : (fast : Bool) → Val → Family (SignImage fast)
  | false => Crypto.BlsFp2SignBit.X86_64.StandardCall.family
  | true => Crypto.BlsFp2SignBit.X86_64.ADX.family

def signLimit (fast : Bool) :=
  if fast then Crypto.BlsFp2SignBit.X86_64.ADX.stepBound else Crypto.BlsFp2SignBit.X86_64.StandardCall.stepBound

structure SignCall (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (signFamily fast base) ra s ev t
  frame : CallFrame s t
  sign : t.mem.readSize .q (s.regs.get .rsi) = signValue (signInput s)
  outside : ∀ p, ¬(Region.mk (s.regs.get .rsp - 344#64) 344).Contains p →
    ¬(Region.mk (s.regs.get .rsi) 8).Contains p → t.mem.read p = s.mem.read p

def SameSign (s t : Cpu) : Prop :=
  s.regs.get .rsp = t.regs.get .rsp ∧ s.regs.get .rdi = t.regs.get .rdi ∧ s.regs.get .rsi = t.regs.get .rsi ∧
    s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

section
open Crypto.BlsFp2SignBit.X86_64.StandardCall

def standardSignRights (base : Val) (ra : Authority) (s : Cpu) :=
  parserAuthority ra (Crypto.BlsFp2SignBit.X86_64.StandardCall.scope base s) (fun p => ∃ i, (imageRegion base i).Contains p)

def standardSignReady (base : Val) (ra : Authority) (s : Cpu) : Prop :=
  ∃ c : Invocation base, c.authority = standardSignRights base ra s ∧ c.cpu = s

private theorem standard_input (s : Cpu) :
    BlsFp2SignBit.reference (readLimbs s.mem (Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient s false).base).bytes
        (readLimbs s.mem (Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient s true).base).bytes = signValue (signInput s) := by
  simp only [Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient, Crypto.HMACSHA256.regionSlice,
    Bool.false_eq_true, if_false, if_true, BitVec.add_zero, native_limbs]
  rfl

private theorem standard_sign_call {c : Invocation base} {e f : List Event}
    (auth : c.authority = standardSignRights base ra c.cpu) (path : Path c s t e f) :
    SignCall false base ra c.cpu (events c s t e f) (finished t) := by
  have replay := path.replay
  rw [auth] at replay
  have res := path.result
  refine ⟨parser_outer (outer := ra) (scope := Crypto.BlsFp2SignBit.X86_64.StandardCall.scope base c.cpu)
    (code := fun p => ∃ i, (imageRegion base i).Contains p) replay,
    ⟨res.link, res.sp, res.live, res.saved⟩, ?_, ?_⟩
  · exact res.word.trans (standard_input _)
  · intro p stk dst
    apply replay.keeps_unwritable
    intro hit
    rcases hit.2 with inside | inside
    · apply stk
      simpa only [Crypto.BlsFp2SignBit.X86_64.StandardCall.ownedStack, Crypto.BlsFp2SignBit.X86_64.StandardCall.wideStack, Crypto.BlsFp2SignBit.X86_64.StandardCall.stack,
        Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using inside
    · exact dst inside

theorem standard_sign_pair (l : standardSignReady base ra s) (r : standardSignReady base rb t)
    (same : SameSign s t) : ∃ e u v, e.length ≤ signLimit false ∧
      SignCall false base ra s e u ∧ SignCall false base rb t e v := by
  obtain ⟨c, hc, rfl⟩ := l
  obtain ⟨d, hd, rfl⟩ := r
  obtain ⟨_, _, _, _, p⟩ := native_path c
  obtain ⟨_, _, _, _, q⟩ := native_path d
  have equal := public_trace (a := c) (b := d) same p q
  have call := standard_sign_call hd q
  rw [← equal] at call
  exact ⟨_, _, _, p.length_le, standard_sign_call hc p, call⟩

end

section
open Crypto.BlsFp2SignBit.X86_64.ADX

def adxSignRights (base : Val) (ra : Authority) (s : Cpu) :=
  parserAuthority ra (Crypto.BlsFp2SignBit.X86_64.ADX.scope base s) (fun p => ∃ i, (imageRegion base i).Contains p)

def adxSignReady (base : Val) (ra : Authority) (s : Cpu) : Prop :=
  ∃ c : Invocation base, c.authority = adxSignRights base ra s ∧ c.cpu = s

private theorem adx_input (s : Cpu) :
    BlsFp2SignBit.reference (readLimbs s.mem (Crypto.BlsFp2SignBit.X86_64.ADX.coefficient s false).base).bytes
        (readLimbs s.mem (Crypto.BlsFp2SignBit.X86_64.ADX.coefficient s true).base).bytes = signValue (signInput s) := by
  simp only [Crypto.BlsFp2SignBit.X86_64.ADX.coefficient, Crypto.HMACSHA256.regionSlice,
    Bool.false_eq_true, if_false, if_true, BitVec.add_zero, native_limbs]
  rfl

private theorem adx_sign_call {c : Invocation base} {e f : List Event}
    (auth : c.authority = adxSignRights base ra c.cpu) (path : Path c s t e f) :
    SignCall true base ra c.cpu (events c s t e f) (finished t) := by
  have replay := path.replay
  rw [auth] at replay
  have res := path.result
  refine ⟨parser_outer (outer := ra) (scope := Crypto.BlsFp2SignBit.X86_64.ADX.scope base c.cpu)
    (code := fun p => ∃ i, (imageRegion base i).Contains p) replay,
    ⟨res.link, res.sp, res.live, res.saved⟩, ?_, ?_⟩
  · exact res.word.trans (adx_input _)
  · intro p stk dst
    apply replay.keeps_unwritable
    intro hit
    rcases hit.2 with inside | inside
    · apply stk
      simpa only [Crypto.BlsFp2SignBit.X86_64.ADX.ownedStack, Crypto.BlsFp2SignBit.X86_64.ADX.wideStack, Crypto.BlsFp2SignBit.X86_64.ADX.stack,
        Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using inside
    · exact dst inside

theorem adx_sign_pair (l : adxSignReady base ra s) (r : adxSignReady base rb t)
    (same : SameSign s t) : ∃ e u v, e.length ≤ signLimit true ∧
      SignCall true base ra s e u ∧ SignCall true base rb t e v := by
  obtain ⟨c, hc, rfl⟩ := l
  obtain ⟨d, hd, rfl⟩ := r
  obtain ⟨_, _, _, _, p⟩ := native_path c
  obtain ⟨_, _, _, _, q⟩ := native_path d
  have equal := public_trace (a := c) (b := d) same p q
  have call := adx_sign_call hd q
  rw [← equal] at call
  exact ⟨_, _, _, p.length_le, adx_sign_call hc p, call⟩

end

def SignReady (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) : Prop :=
  if fast then adxSignReady base ra s else standardSignReady base ra s

theorem sign_pair (l : SignReady fast base ra s) (r : SignReady fast base rb t)
    (same : SameSign s t) : ∃ e u v, e.length ≤ signLimit fast ∧
      SignCall fast base ra s e u ∧ SignCall fast base rb t e v := by
  cases fast
  · exact standard_sign_pair l r same
  · exact adx_sign_pair l r same

#print axioms standard_sign_pair
#print axioms adx_sign_pair
#print axioms sign_pair

end Crypto.BlsG2Uncompress.X86_64
