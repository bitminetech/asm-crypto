import Proofs.Secp256k1PointMul.X86SelectRound
import Proofs.Secp256k1PointMul.X86PublicFragments

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents)

attribute [local irreducible] execute

set_option maxRecDepth 18000
set_option maxHeartbeats 300000

private theorem word_select_grants {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (i : Fin 12) (cursor : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    DataGrants a select s := by
  have left := word_grants w i cursor 0 (by decide)
  have right := word_grants w i cursor 96 (by decide)
  apply select_grants s w.live
  · simpa only [BitVec.add_zero] using left.1
  · exact right.1
  · simpa only [BitVec.add_zero] using left.2

theorem select_trace_public {base : Val} {a c : Authority} {s t : Cpu} {bit other : Bool}
    (w : Work base a s) (v : Work base c t)
    (pcS : s.rip = base + 344#64) (pcT : t.rip = base + 344#64)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (zeroS : s.regs.get .rcx = 0#64) (zeroT : t.regs.get .rcx = 0#64)
    (maskS : s.regs.get .rax = if bit then -1#64 else 0#64)
    (maskT : t.regs.get .rax = if other then -1#64 else 0#64)
    (n : Nat) (fits : n ≤ 12) : selectTrace s n = selectTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 12 := ⟨n, by omega⟩
    obtain ⟨pathS, hereS⟩ := select_prefix s bit w pcS zeroS maskS n (by omega)
    obtain ⟨pathT, hereT⟩ := select_prefix t other v pcT zeroT maskT n (by omega)
    have spS := hereS.frame .rsp (by decide) (by decide) (by decide)
    have spT := hereT.frame .rsp (by decide) (by decide) (by decide)
    have midS := w.after_replay pathS spS hereS.live
    have midT := v.after_replay pathT spT hereT.live
    have liveS := (select_prefix s bit w pcS zeroS maskS (n + 1) fits).2.live
    have liveT := (select_prefix t other v pcT zeroT maskT (n + 1) fits).2.live
    have pc : (selectPrefix s n).rip = (selectPrefix t n).rip := by rw [hereS.pc, hereT.pc, pcS, pcT]
    have addresses : selectAddress (selectPrefix s n) = selectAddress (selectPrefix t n) := by
      simp only [selectAddress, spS, spT, hereS.cursor, hereT.cursor, stack]
    have events : dataEvents select (selectPrefix s n) = dataEvents select (selectPrefix t n) := by
      simp only [select_data _ hereS.live, select_data _ hereT.live, selectOther, addresses]
    have current := fragment_public (ops := select) (s := selectPrefix s n) (t := selectPrefix t n) local_checked.2.2.1 pc liveS liveT
      (word_select_grants midS i hereS.cursor) (word_select_grants midT i hereT.cursor) events
    change selectTrace s n ++ parentTrace select (selectPrefix s n) =
      selectTrace t n ++ parentTrace select (selectPrefix t n)
    rw [ih (by omega), current]


end Crypto.Secp256k1.PointMul.X86_64
