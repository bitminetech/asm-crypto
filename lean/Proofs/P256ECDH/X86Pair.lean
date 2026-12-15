import Proofs.P256ECDH.X86AffineExtent
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)
open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

def codeRegion (base : Val) (r : Image) : Region := ⟨(family base).address r, byteLength ((family base).bytes r)⟩
def borrowScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (codeRegion base i).Contains p) ∨ (returnSlot s).Contains p ∨
    (constants base).Contains p ∨ (input s).Contains p ∨ (peerInput s).Contains p
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : Initial base authority cpu
  loader : LoaderTable base cpu
  placement : Placement base authority cpu
  literals : TableValues base cpu
  codeValid : ∀ i, (codeRegion base i).Valid
  permissions : ScopedAuthority (borrowScope base cpu) authority

abbrev Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

theorem Call.extents {base : Val} (c : Call base) : AffineCodeExtents base := by
  refine ⟨?_, affine_multiply_extent c.placement⟩
  exact c.codeValid (.affine (.leaf .power))

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  peer : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  bytes : initialKey s = initialKey t
  acceptance : valid (inputValue s) = valid (inputValue t)


open Crypto.P256.PointLoad.X86_64 (Resources clipped OrdinaryReturn)
open Crypto.P256.PointMul.X86_64 (restoreCode)
open Crypto.ChaCha20.X86_64 (execute)

private theorem load_pair {base : Val} (cs ct : Call base)
    (same : SamePublic cs.cpu ct.cpu) (a b : Resources (loadBase base))
    (ha : a.cpu = loadStart cs.cpu) (hb : b.cpu = loadStart ct.cpu) :
    PointLoad.X86_64.SamePublic (clipped a) (clipped b) := by
  have l := load_started cs.entry cs.placement
  have r := load_started ct.entry ct.placement
  refine ⟨?_,?_,?_,?_,?_⟩
  · change a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
    rw [ha,hb,l.peer,r.peer,same.peer]
  · change a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
    rw [ha,hb,l.target,r.target,same.stack]
  · change a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
    rw [ha,hb,l.stack,r.stack,same.stack]
  · change a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
    rw [ha,hb,l.link,r.link]
  · change initialKey a.cpu = initialKey b.cpu
    rw [ha,hb,key_same cs.entry l,key_same ct.entry r,same.bytes]

private theorem after_loader {base : Val} (c : Call base)
    (a : Resources (loadBase base)) (ha : a.cpu = loadStart c.cpu) (eq : a.authority = c.authority)
    {events out} (path : LinkedReplay (PointLoad.X86_64.family (loadBase base))
      (clipped a).authority a.cpu events out) (ret : OrdinaryReturn (clipped a) out) :
    LinkedReplay (family base) c.authority c.cpu (peerEvents c.cpu events out) (execute peerGate out) ∧
    PeerResult base c.cpu (execute peerGate out) ∧ out.rip = base + 39#64 ∧ out.ms = none := by
  obtain ⟨run,res⟩ := restore_peer a path ret
  rw [ha,eq] at run
  rw [ha] at res
  obtain ⟨full,h,pc⟩ := peer_run c.entry c.placement run res
  exact ⟨full,h,pc,res.live⟩

theorem validated_pair {base : Val} (cs ct : Call base) (same : SamePublic cs.cpu ct.cpu) :
    ∃ x y events, LinkedReplay (family base) cs.authority cs.cpu events x ∧
    LinkedReplay (family base) ct.authority ct.cpu events y ∧
    PeerResult base cs.cpu x ∧ PeerResult base ct.cpu y ∧ events.length ≤ 2015 := by
  obtain ⟨a,ha,ea⟩ := resources cs.entry cs.placement cs.loader
  obtain ⟨b,hb,eb⟩ := resources ct.entry ct.placement ct.loader
  obtain ⟨events,u,v,left,right,ru,rv,bound⟩ :=
    PointLoad.X86_64.paired (load_pair cs ct same a b ha hb)
  obtain ⟨px,rx,xpc,xl⟩ := after_loader cs a ha ea left ru
  obtain ⟨py,ry,ypc,yl⟩ := after_loader ct b hb eb right rv
  have eq : peerEvents cs.cpu events u = peerEvents ct.cpu events v := by
    unfold peerEvents
    rw [start_public cs.entry ct.entry same.stack,peer_gate_public (xpc.trans ypc.symm) xl yl]
  rw [← eq] at py
  refine ⟨_,_,_,px,py,rx,ry,?_⟩
  simp only [peerEvents,startEvents,List.length_append,parent_trace_length,List.length_singleton]
  change 12 + 1 + events.length + 2 ≤ 2015
  omega

theorem paired {base : Val} (cs ct : Call base) (same : SamePublic cs.cpu ct.cpu) :
    ∃ x y events, LinkedReplay (family base) cs.authority cs.cpu events x ∧
      LinkedReplay (family base) ct.authority ct.cpu events y := by
  obtain ⟨x,y,events,left,right,rx,ry,bound⟩ := validated_pair cs ct same
  have hx := rx.value
  have hy := ry.value
  cases peer : basePoint (initialKey cs.cpu) with
  | none =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    obtain ⟨la,_⟩ := peer_rejected cs.entry left rx peer
    obtain ⟨lb,_⟩ := peer_rejected ct.entry right ry pt
    rw [peer] at hx
    rw [pt] at hy
    have eq := restore_public (hx.1.trans hy.1.symm)
      (rx.stack.trans ((congrArg (· - 344#64) same.stack).trans ry.stack.symm)) rx.live ry.live
    rw [← eq] at lb
    exact ⟨_,_,_,la,lb⟩
  | some q =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    rw [peer] at hx
    rw [pt] at hy
    have ke := load_key_public (hx.1.trans hy.1.symm)
      (rx.input.trans (same.input.trans ry.input.symm)) rx.live ry.live
    letI : Prefix cs.cpu := completePrefix cs.cpu x events q
    letI : Prefix ct.cpu := completePrefix ct.cpu y events q
    have a := peer_accepted cs.entry left rx bound peer
    have b := peer_accepted ct.entry right ry bound pt
    have start : prefixEvents cs.cpu = prefixEvents ct.cpu := congrArg (events ++ ·) ke
    cases decision : valid (inputValue cs.cpu) with
    | true =>
      exact accepted_pair a b cs.placement ct.placement cs.literals ct.literals cs.extents
        same.stack start same.output decision (same.acceptance.symm.trans decision)
    | false =>
      obtain ⟨trace,pa,pb,_,_⟩ := rejected_pair a b same.stack start decision (same.acceptance.symm.trans decision)
      exact ⟨_,_,trace,pa,pb⟩

end Crypto.P256.ECDH.X86_64
