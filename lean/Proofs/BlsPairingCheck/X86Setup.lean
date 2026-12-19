import Proofs.BlsPairingCheck.X86Events

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved prepared_saved call_sp)
open Crypto.BlsMillerLoop (Dispatch)

def Site.arguments (l : Layout) (i k : Nat) (s : X86.Cpu) : Site → Prop
  | .g1 => G1Args l i k s
  | .g2 => G2Args l i k s ∧ s.regs.get .rbx = l.row k
  | .miller => MillerArgs l k s
  | .conj => ConjArgs l s
  | .mul => MulArgs l s
  | .final => FinalArgs l s

structure Setup (site : Site) (l : Layout) (i n k : Nat) (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  pc : t.rip = s.rip + BitVec.ofNat 64 site.argBytes
  mem : t.mem = s.mem
  pointers : Pointers l i n k t
  args : site.arguments l i k t

variable {s t : X86.Cpu} {l : Layout} {i n k : Nat} {len : Word}
variable {site : Site} {start u : X86.Cpu} {base : Word}

theorem setup_of_prepared (h : Pointers l i n k s) (live : s.ms = none)
    (prep : BlsMillerLoop.X86_64.Prepared s t (BitVec.ofNat 64 site.argBytes))
    (args : site.arguments l i k t) : Setup site l i n k s t :=
  ⟨Preserved.of_carried (prepared_saved prep) prep.stack (prep.live.trans live.symm),
    prep.pc,prep.memory,h.carry (prepared_saved prep),args⟩

theorem setup_g2 (h : Pointers l i n k s) (room : k < 4) (live : s.ms = none) :
    Setup .g2 l i n k s (execute g2Args s) := by
  obtain ⟨fixed,pc,mem,pointers,row,args⟩ := prepare_g2 h room live
  exact ⟨fixed,pc,mem,pointers,args,row⟩

theorem setup_g1 (h : Pointers l i n k s) (row : s.regs.get .rbx = l.row k) (live : s.ms = none) :
    Setup .g1 l i n k s (execute g1Args s) := by
  obtain ⟨prep,args⟩ := prepare_g1 h.current row live
  exact setup_of_prepared h live prep args

theorem setup_miller (h : Pointers l i n k s) (live : s.ms = none) :
    Setup .miller l i n k s (execute millerArgs s) := by
  obtain ⟨prep,args⟩ := prepare_miller h.work h.count live
  exact setup_of_prepared h live prep args

theorem setup_conj (h : Pointers l i n k s) (live : s.ms = none) :
    Setup .conj l i n k s (execute conjArgs s) := by
  obtain ⟨prep,args⟩ := prepare_conj h.work live
  exact setup_of_prepared h live prep args

theorem setup_mul (h : Pointers l i n k s) (live : s.ms = none) :
    Setup .mul l i n k s (execute mulArgs s) := by
  obtain ⟨prep,args⟩ := prepare_mul h.work live
  exact setup_of_prepared h live prep args

theorem setup_final (h : Pointers l i n k s) (live : s.ms = none) :
    Setup .final l i n k s (execute mulArgs s) := by
  obtain ⟨prep,args⟩ := prepare_mul h.work live
  exact setup_of_prepared h live prep ⟨args.left,args.right,args.output⟩

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

theorem Site.arguments.called (a : site.arguments l i k t) (base : Word) :
    site.arguments l i k (entered base site.offset site.delta t) := by
  cases site with
  | g2 =>
    obtain ⟨args,row⟩ := a
    have keep : Carried t (entered base Site.g2.offset Site.g2.delta t) := entered_saved
    exact ⟨args.called _ _ _,keep.rbx.trans row⟩
  | g1 => exact G1Args.called _ _ _ a
  | miller => exact MillerArgs.called _ _ _ a
  | conj => exact ConjArgs.called _ _ _ a
  | mul => exact MulArgs.called _ _ _ a
  | final => exact FinalArgs.called _ _ _ a

theorem Setup.dispatch (h : Setup site l i n k s t) (base : Word) (top : s.regs.get .rsp = (stack start).body)
    (fits : (stack start).fits) :
    Dispatch (stack start) (memory s) (memory (entered base site.offset site.delta t)) :=
  X86_64.dispatch _ _ _ h.mem (h.fixed.stack.trans top) fits

theorem Setup.top (h : Setup site l i n k s t) (base : Word)
    (body : s.regs.get .rsp = (stack start).body) :
    (entered base site.offset site.delta t).regs.get .rsp = (stack start).child := by
  rw [call_sp,h.fixed.stack,body]
  rfl

theorem Setup.resume (h : Setup site l i n k s t) (live : s.ms = none)
    (post : Returned (entered base site.offset site.delta t) u) :
    Preserved s u ∧ u.rip = site.linkValue base ∧ Pointers l i n k u ∧
    (site = .g2 → u.regs.get .rbx = l.row k) := by
  have keep : Carried t u := entered_saved.trans post.kept
  have stack : u.regs.get .rsp = t.regs.get .rsp := by
    rw [post.sp,call_sp]
    bv_omega
  refine ⟨h.fixed.trans (Preserved.of_carried keep stack (post.live.trans (h.fixed.live.trans live).symm)),
    post.pc.trans (BlsMillerLoop.X86_64.call_link _ _ _ _),h.pointers.carry keep,?_⟩
  intro eq
  subst site
  exact keep.rbx.trans h.args.2

#print axioms setup_of_prepared
#print axioms setup_g2
#print axioms setup_g1
#print axioms setup_miller
#print axioms setup_conj
#print axioms setup_mul
#print axioms setup_final
#print axioms Site.arguments.called
#print axioms Setup.dispatch
#print axioms Setup.top
#print axioms Setup.resume

end Crypto.BlsPairingCheck.X86_64
