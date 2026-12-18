import Proofs.BlsAggregate.X86Space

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


open Crypto.BlsG2Uncompress.X86_64 (linkedRegion completedFamily linkedCode linkedLiteral
  callerInput callerLink callerFrame callerOutput callerScope callerAuthority CallerResources
  LayoutView BodyRoom bodyAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase)

def parserShared (fast : Bool) (base p : Val) :=
  linkedCode fast base p ∨ ∃ u, linkedLiteral fast base u p

structure ParserView (fast : Bool) (o : Cpu) (i : Nat) (u : Cpu) : Prop where
  stack : u.regs.get .rsp = (layoutAt o).low - 8#64
  input : u.regs.get .rdi = ((header o).slot i).base
  scratch : u.regs.get .rsi = (layoutAt o).low + 288#64
  link : u.mem.readSize .q (u.regs.get .rsp) = o.rip + 370#64
  image : ∀ p, parserShared fast (Child.parse.receiver o.rip) p → u.mem.read p = o.mem.read p

/-- Static code, literal and permission requirements for every valid signature slot.
    The caller need not constrain the initial scratch bytes or the signature encoding. -/
structure ParserImage (fast : Bool) (base : Val) (o : Cpu) (a : Authority) : Prop where
  valid : ∀ i, (linkedRegion fast base i).Valid
  code : ∀ i, loaded ((completedFamily fast base).bytes i) ((completedFamily fast base).address i) o
  invalid : canonical (base + 0x5c3#64) = true
  finite : canonical (base + 0x1b6#64) = true
  separate : ∀ p, (layoutAt o).area.Contains p → ¬parserShared fast base p
  entry : ∀ i < (header o).count, ∀ u, ParserView fast o i u →
    BlsG1Neg.X86_64.CodeAuthority (BlsG2Uncompress.X86_64.instructions fast) base (callerAuthority fast base u a)
  grants : ∀ i < (header o).count, ∀ u, ParserView fast o i u → u.rip = base → u.ms = none →
    BlsG1Uncompress.X86_64.DataGrants (callerAuthority fast base u a) BlsG2Uncompress.X86_64.capture u
  placement : ∀ i < (header o).count, ∀ u, ParserView fast o i u → ∀ v, LayoutView fast base u v →
    BodyRoom fast base (bodyAuthority u false (callerAuthority fast base u a))
      (bodyAuthority u true (callerAuthority fast base u a)) v

variable {fast : Bool} {o u : Cpu} {a : Authority} {i : Nat} {k : BLSSignature} {q : G2}

theorem Access.parse (r : Access o a) (c : ParserImage fast (Child.parse.receiver o.rip) o a)
    (lt : i < (header o).count) (h : Parsing o i k q u) :
    CallerResources fast (Child.parse.receiver o.rip) a u := by
  let base := Child.parse.receiver o.rip
  have g := r.placed.good
  have view : ParserView fast o i u :=
    ⟨h.regs.stack,h.source,h.dest,h.link,fun p hit =>
      r.unchanged h.acc.stable p (fun w => c.separate p w hit)⟩
  have inp : callerInput u = (header o).slot i := by rw [callerInput,h.source];rfl
  have out : callerOutput u = (layoutAt o).point := by rw [callerOutput,h.dest,Stack.point_eq];rfl
  have frame : callerFrame u = childFrame o 1728 := by rw [callerFrame,h.regs.stack];rfl
  have link : callerLink u = childLink o := by rw [callerLink,h.regs.stack];rfl
  have valid : (callerInput u).Valid := by rw [inp];exact r.placed.input.slot_valid i lt
  have slot : ∀ p, (callerInput u).Contains p → (header o).region.Contains p := by
    rw [inp];exact r.placed.input.slot_inside i lt
  have code (img) : loaded ((completedFamily fast base).bytes img)
      ((completedFamily fast base).address img) u := by
    intro j fit
    have same := view.image _ (.inl (.inl ⟨img,caller_region_contains_offset _ (c.valid img) j fit⟩))
    change UInt8.ofBitVec (u.mem.read ((linkedRegion fast base img).base + BitVec.ofNat 64 j)) = _
    rw [same]
    exact c.code img j fit
  have first : canonical (u.regs.get .rdi) = true ∧
      (callerAuthority fast base u a).readable (u.regs.get .rdi) := by
    have hit : (callerInput u).Contains (u.regs.get .rdi) := by
      simpa [callerInput] using caller_region_contains_offset _ valid 0 (by change 0 < 96;decide)
    have read := r.inputRead _ (slot _ hit)
    exact ⟨read.1,read.2,.inl (.inl hit)⟩
  have outside (j : Nat) (fit : j < 96) : 48 ≤ (u.regs.get .rdi + BitVec.ofNat 64 j - savedBase u).toNat := by
    have area : BlsG2Uncompress.X86_64.saveArea u = childFrame o 48 := by
      change Region.mk (u.regs.get .rsp - 48#64) 48 = _
      rw [h.regs.stack];rfl
    have held := caller_region_contains_offset _ valid j fit
    apply caller_outside_delta (BlsG2Uncompress.X86_64.saveArea u)
    · rw [area];exact r.frameValid (by decide)
    · rw [area]
      exact fun hit => r.placed.listStack _ ⟨slot _ held,g.child_inside _
        (g.pushStack 48 (by change 48+8 ≤ 2464;decide) _ hit)⟩
  refine ⟨⟨by rw [h.entry,BitVec.add_zero],h.live,?_,c.entry i lt u view,c.grants i lt u view h.entry h.live,
    first,outside⟩,?_,?_,?_,?_,valid,?_,?_,c.valid,code,?_,?_,c.invalid,c.finite,c.placement i lt u view⟩
  · exact code (.inl (.inl (.inl (.inl (.inl (.inl ()))))))
  · rw [h.regs.stack];exact Nat.le_trans (by decide : 1728 ≤ 2456) r.stack.1
  · rw [h.regs.stack];exact r.stack.2
  · rw [inp];exact r.placed.input.aligned _
  · rw [out];exact r.point
  · rw [out];exact r.pointValid
  · rw [link];exact r.linkValidChild
  · rw [frame,out]
    exact fun p hit => r.apart p ⟨g.pushStack 1728 (by change 1728+8 ≤ 2464;decide) _ hit.1,g.point_inside p hit.2⟩
  · intro p owned shared
    have narrow : (callerFrame u).Contains p → (layoutAt o).callee.Contains p := by
      rw [frame];exact g.pushStack 1728 (by change 1728+8 ≤ 2464;decide) p
    have work : (callerOutput u).Contains p → (layoutAt o).workspace.Contains p := by
      rw [out];exact g.point_inside p
    have stack := owned.elim (fun h => g.child_inside _ (narrow h)) (fun h => r.inside _ (work h))
    rcases shared with reads | ret | insns | lit
    · exact r.placed.listStack p ⟨slot p reads,stack⟩
    · rw [link] at ret
      rcases owned with child | dest
      · rw [frame] at child
        exact r.frameLink (by decide : 1728 ≤ 2456) p ⟨child,ret⟩
      · exact r.apart p ⟨r.linkInside _ ret,work dest⟩
    · exact c.separate p stack (.inl insns)
    · exact c.separate p stack (.inr ⟨u,lit⟩)

#print axioms Access.parse

end Crypto.BlsAggregate.X86_64
