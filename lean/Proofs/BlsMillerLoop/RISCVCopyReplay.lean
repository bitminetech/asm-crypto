import Proofs.BlsMillerLoop.RISCVReplay
import Proofs.BlsMillerLoop.RISCVMove

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op copyCycle zeroCycle execute ReadWindow WriteWindow
  copy_prefix loop loop_succ loopObservations word_copy_grants word_zero_grants zero_prefix DataGrants)

theorem LinkedReplay.granted {base : Addr} {s out : CPU} {events : List (List Crypto.RISCV64.Access)}
    (run : LinkedReplay base s events out) (access : Crypto.RISCV64.Access) (h : access.permitted s.mem = true) :
    access.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | @step s _ op _ _ _ _ ih => exact ih (op.granted s access h)

theorem copy_replay {start s : CPU} (off : Nat) (check : checkFragment off copyCycle = true) (placed : Placed start s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (total : Nat) (fits : total ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 total)
    (d : (copiedRegion (s.reg 30) total).Valid) (r : (copiedRegion (s.reg 29) total).Valid)
    (apart : (copiedRegion (s.reg 30) total).Disjoint (copiedRegion (s.reg 29) total))
    (reads : ReadWindow (copiedRegion (s.reg 29) total) s.mem)
    (writes : WriteWindow (copiedRegion (s.reg 30) total) s.mem)
    (n : Nat) (runs : n ≤ total) :
    LinkedReplay start.pc s (loopObservations copyCycle n s) (loop copyCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := loop copyCycle n s
    obtain ⟨copy, atPC⟩ := copy_prefix s total fits d r apart cnt n (by omega)
    have stays : mid.pc = start.pc + BitVec.ofNat 64 off := by
      rw [atPC, if_neg (by omega), pc]
    have ready := earlier.keeps_placement placed
    have srcEq : mid.reg 29#5 = (copiedRegion (s.reg 29) total).base + BitVec.ofNat 64 (8 * n) := copy.source
    have dstEq : mid.reg 30#5 = (copiedRegion (s.reg 30) total).base + BitVec.ofNat 64 (8 * n) := copy.target
    have rd : (Crypto.RISCV64.Access.read (mid.reg 29#5) .double).permitted mid.mem = true := by
      rw [srcEq]
      exact earlier.granted _ (reads _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have wr : (Crypto.RISCV64.Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [dstEq]
      exact earlier.granted _ (writes _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have after := replay_observations (fragment_ready check stays ready (word_copy_grants mid rd wr)) ready
    rw [loop_succ]
    exact earlier.append after


theorem transfer_replay {start s : CPU} {b : Buffers} {site : Nat}
    (sq : Bool) (v : b.Valid) (a : Pointers b s) (placed : Placed start s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 site)
    (check : checkFragment site (setCopy sq) = true)
    (body : checkFragment (site + (if sq then 8 else 10)) copyCycle = true)
    (reads : ReadWindow (copiedRegion (b.src sq) 72) s.mem)
    (writes : WriteWindow b.output s.mem) :
    LinkedReplay start.pc s (transferTrace s sq) (loop copyCycle 72 (execute (setCopy sq) s)) := by
  let u := execute (setCopy sq) s
  have grants : DataGrants (setCopy sq) s := by cases sq <;> exact ⟨rfl,rfl,rfl,trivial⟩
  have first := fragment_observations check pc placed grants
  obtain ⟨src,dst,cnt,next,mem,_⟩ := set_copy a sq
  have atPC : u.pc = start.pc + BitVec.ofNat 64 (site + (if sq then 8 else 10)) := by
    rw [next,pc,BitVec.add_assoc,BitVec.ofNat_add]
    cases sq <;> rfl
  refine first.append (copy_replay _ body (first.keeps_placement placed) atPC 72 (by decide)
    cnt ?_ ?_ ?_ ?_ ?_ 72 (by decide))
  · rw [dst];exact v.output
  · rw [src];exact (v.src sq).1
  · rw [src,dst];exact v.apart sq
  · rw [src,mem];exact reads
  · rw [dst,mem];exact writes

#print axioms LinkedReplay.granted
#print axioms copy_replay
#print axioms transfer_replay

end Crypto.BlsMillerLoop.RISCV64
