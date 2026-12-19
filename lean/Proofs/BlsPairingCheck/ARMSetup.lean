import Proofs.BlsPairingCheck.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved prepared_saved call_sp)
open Crypto.BlsMillerLoop (Dispatch)

def Site.arguments (l : Layout) (i k : Nat) (s : Arm64.State) : Site → Prop
  | .g1 => G1Args l i k s
  | .g2 => G2Args l i k s ∧ s.readReg64 .x25 = l.row k
  | .miller => MillerArgs l k s
  | .conj => ConjArgs l s
  | .mul => MulArgs l s
  | .final => FinalArgs l s

structure Setup (site : Site) (l : Layout) (i n k : Nat) (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  pc : t.pc = s.pc + BitVec.ofNat 64 site.argBytes
  mem : t.mem = s.mem
  pointers : Pointers l i n k t
  args : site.arguments l i k t

variable {s t : Arm64.State} {l : Layout} {i n k : Nat} {len : Word}
variable {site : Site} {start u : Arm64.State} {base : Word}

theorem setup_of_prepared (h : Pointers l i n k s)
    (prep : BlsMillerLoop.ARM64.Prepared s t (BitVec.ofNat 64 site.argBytes))
    (args : site.arguments l i k t) : Setup site l i n k s t :=
  ⟨Preserved.of_carried (prepared_saved prep) prep.stack prep.live,
    prep.pc,prep.memory,h.carry (prepared_saved prep),args⟩

theorem setup_g2 (h : Pointers l i n k s) (room : k < 4) :
    Setup .g2 l i n k s (runDecoded g2Args s) := by
  obtain ⟨fixed,pc,mem,pointers,row,args⟩ := prepare_g2 h room
  exact ⟨fixed,pc,mem,pointers,args,row⟩

theorem setup_g1 (h : Pointers l i n k s) (row : s.readReg64 .x25 = l.row k) :
    Setup .g1 l i n k s (runDecoded g1Args s) := by
  obtain ⟨prep,args⟩ := prepare_g1 h.current row
  exact setup_of_prepared h prep args

theorem setup_miller (h : Pointers l i n k s) :
    Setup .miller l i n k s (runDecoded millerArgs s) := by
  obtain ⟨prep,args⟩ := prepare_miller h.work h.count
  exact setup_of_prepared h prep args

theorem setup_conj (h : Pointers l i n k s) :
    Setup .conj l i n k s (runDecoded conjArgs s) := by
  obtain ⟨prep,args⟩ := prepare_conj h.work
  exact setup_of_prepared h prep args

theorem setup_mul (h : Pointers l i n k s) :
    Setup .mul l i n k s (runDecoded mulArgs s) := by
  obtain ⟨prep,args⟩ := prepare_mul h.work
  exact setup_of_prepared h prep args

theorem setup_final (h : Pointers l i n k s) :
    Setup .final l i n k s (runDecoded mulArgs s) := by
  obtain ⟨prep,args⟩ := prepare_mul h.work
  exact setup_of_prepared h prep ⟨args.left,args.right,args.output⟩

theorem Site.arguments.called (a : site.arguments l i k t) (base : Word) :
    site.arguments l i k (entered base site.offset site.delta t) := by
  cases site with
  | g2 =>
    obtain ⟨args,row⟩ := a
    have keep : Carried t (entered base Site.g2.offset Site.g2.delta t) := entered_saved
    exact ⟨args.called _ _ _,keep.x25.trans row⟩
  | g1 => exact G1Args.called _ _ _ a
  | miller => exact MillerArgs.called _ _ _ a
  | conj => exact ConjArgs.called _ _ _ a
  | mul => exact MulArgs.called _ _ _ a
  | final => exact FinalArgs.called _ _ _ a

theorem Setup.dispatch (h : Setup site l i n k s t) (base : Word)
    (start : Arm64.State) :
    Dispatch (stack start) (memory s) (memory (entered base site.offset site.delta t)) :=
  ARM64.dispatch _ _ _ h.mem (stack start)

theorem Setup.top (h : Setup site l i n k s t) (base : Word)
    (body : s.sp = (stack start).body) :
    (entered base site.offset site.delta t).sp = (stack start).child := by
  rw [call_sp,h.fixed.stack,body]
  simp [BlsMillerLoop.Stack.child,stack]

theorem Setup.resume (h : Setup site l i n k s t) (live : s.status = .Running)
    (post : Returned (entered base site.offset site.delta t) u) :
    Preserved s u ∧ u.pc = site.linkValue base ∧ Pointers l i n k u ∧
    (site = .g2 → u.readReg64 .x25 = l.row k) := by
  have keep : Carried t u := entered_saved.trans post.kept
  have stack : u.sp = t.sp := by
    rw [post.sp,call_sp]

  refine ⟨h.fixed.trans (Preserved.of_carried keep stack (post.live.trans (h.fixed.live.trans live).symm)),
    post.pc.trans (BlsMillerLoop.ARM64.call_link _ _ _ _),h.pointers.carry keep,?_⟩
  intro eq
  subst site
  exact keep.x25.trans h.args.2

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

end Crypto.BlsPairingCheck.ARM64
