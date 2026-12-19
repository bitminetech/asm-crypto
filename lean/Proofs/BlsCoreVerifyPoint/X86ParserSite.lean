import Proofs.BlsCoreVerifyPoint.X86Parser

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Uncompress.X86_64 (callerEncoded CallerPublic)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG2Uncompress.X86_64

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase)

structure ParserSite (fast : Bool) (base : Val) (outer : Authority) (s : Cpu) : Prop where
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  image : loaded (instructions fast) base s
  entry : CodeAuthority (instructions fast) base (callerAuthority fast base s outer)
  save : DataGrants (callerAuthority fast base s outer) BlsG2Uncompress.X86_64.capture s
  read : canonical (s.regs.get .rdi) = true ∧ (callerAuthority fast base s outer).readable (s.regs.get .rdi)
  codeValid : ∀ i, (linkedRegion fast base i).Valid
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded ((completedFamily fast base).bytes i)
    ((completedFamily fast base).address i) s
  separate : ∀ p, (callerScope fast base s).exclusive p → ¬(callerScope fast base s).shared p
  invalid : canonical (base + 0x5c3#64) = true
  finite : canonical (base + 0x1b6#64) = true
  placement : ∀ v, LayoutView fast base s v →
    BodyRoom fast base (bodyAuthority s false (callerAuthority fast base s outer))
      (bodyAuthority s true (callerAuthority fast base s outer)) v

theorem parser_call (p : Entry l msg dst base fast auth a)
    (h : Landing l msg (stack a) fast base .parse s)
    (u : ParserSite fast (parserBase fast base) auth s) : CallerResources fast (parserBase fast base) auth s := by
  have v := p.inputs.space
  have g := v.parse_output
  have i : callerInput s = l.sig := by
    change (⟨s.regs.get .rdi,96⟩ : Region) = l.sig
    rw [h.actual.1]
    rfl
  have o : callerOutput s = (⟨l.r,288⟩ : Region) := by
    change (⟨s.regs.get .rsi,288⟩ : Region) = _
    rw [h.actual.2]
  have f : callerFrame s = stackRegion (stack a).child 1728 := by
    change stackRegion (s.regs.get .rsp) 1728 = _
    rw [h.sp]
  have cap : 1728 ≤ (stack a).depth := by change 1728 ≤ 3688;decide
  have room : 1728 ≤ (s.regs.get .rsp).toNat := by rw [h.sp];exact cap.trans (Stack.available v.room)
  have outStack : (callerFrame s).Disjoint (callerOutput s) := by
    rw [f,o]
    exact v.outside cap (v.layout.inside .signature)
  have outside : ∀ j < 96, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j - savedBase s).toNat := by
    intro j hj
    have held := caller_region_contains_offset _ v.layout.sig j hj
    rw [h.actual.1,savedBase,h.sp]
    exact caller_outside_delta _ (Stack.child_valid v.room (len := 48) (by change 48 ≤ 3688;decide))
      _ (fun hit => v.signature _ ⟨Stack.child_in v.room (len := 48) (by change 48 ≤ 3688;decide) _ hit,held⟩)
  have link : (callerLink s).Valid := by
    rw [callerLink,h.sp]
    change (stack a).returnSlot.Valid
    rw [← Stack.slice_link]
    exact HMACSHA256.regionSlice_valid _ _ _ (Stack.valid v.room) (by change 3688+8 ≤ 3768;decide)
  exact ⟨⟨by rw [BitVec.add_zero];exact h.pc,h.live,u.image,u.entry,u.save,u.read,outside⟩,room,u.aligned,
    by rw [i];exact v.layout.sigAligned,by rw [o];exact g.2.1,by rw [i];exact v.layout.sig,
    by rw [o];exact g.1,link,u.codeValid,u.loaded,outStack,u.separate,u.invalid,u.finite,u.placement⟩

#print axioms parser_call

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
