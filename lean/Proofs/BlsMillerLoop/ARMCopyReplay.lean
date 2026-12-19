import Proofs.BlsMillerLoop.ARMReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.BlsFp12CyclotomicPow.ARM64 (again moveEvents moveSeries setupEvents)

def skipBytes (sq : Bool) : Nat := if sq then 4 else 8

def transferTrace (b : Buffers) (sq : Bool) (pc sp : Word) (n : Nat) :=
  (if sq then [InstructionObservation.mk pc (pc+4#64) sp sp []] else setupEvents pc sp) ++
    moveSeries (pc + BitVec.ofNat 64 (skipBytes sq)) sp (b.src sq) b.f n

theorem transfer_length (b : Buffers) (sq : Bool) (pc sp : Word) (n : Nat) :
    (transferTrace b sq pc sp n).length = (if sq then 1 else 2) + n*5 := by
  have len (x y : Word) (i : Nat) : (moveSeries x y (b.src sq) b.f i).length = i*5 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [moveSeries,List.length_append,ih,Nat.succ_mul i 5];rfl
  rw [transferTrace,List.length_append,len]
  cases sq <;> rfl

attribute [local irreducible] moving

theorem transfer_replay {base : Word} {s : Arm64.State} {b : Buffers} {site : Nat}
    (sq : Bool) (v : b.Valid) (a : Pointers b s) (live : s.status = .Running)
    (load : (program base).CodeLoaded s.mem) (pc : s.pc = base + BitVec.ofNat 64 site)
    (check : checkStraightLine program site (copyStart sq) = true)
    (body : checkStraightLine program (site+skipBytes sq) (copyBody sq) = true)
    (jump : decodeAt program (site+skipBytes sq+16) = some again) (small : site+skipBytes sq+16 < 2^64)
    (read : ∀ i : Fin 72, s.mem.canRead (b.src sq + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (write : ∀ i : Fin 72, s.mem.canWrite (b.f + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (bound : n ≤ 72) :
    Path base s (transferTrace b sq s.pc s.sp n) (moving sq s n) := by
  induction n with
  | zero =>
    have ok := (set_copy a sq).2.2.2.2.2.1.trans live
    have path := fragment_exact load check pc ok
    rw [moving_zero]
    have seen : decodedEvents (copyStart sq) s = transferTrace b sq s.pc s.sp 0 := by
      cases sq
      · simp (config := {decide := true}) [transferTrace,moveSeries,copyStart,setupEvents,decodedEvents,
          instructionObservation,dataAccesses,Crypto.Poly1305.ARM64.addImm,Arm64.execInstWithSvc,
          Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.advancePC,Arm64.State.writeReg,Arm64.State.writeReg64,BitVec.add_assoc]
      · rfl
    rwa [seen] at path
  | succ i ih =>
    have hi : i < 72 := by omega
    have earlier := ih (by omega)
    let u := moving sq s i
    have h : Progress b sq s u i := progress v a sq read write i (by omega)
    have atPC : u.pc = s.pc + BitVec.ofNat 64 (skipBytes sq) := by
      rw [h.pc,if_neg (by omega)]
      cases sq <;> rfl
    have sitePC : u.pc = base + BitVec.ofNat 64 (site+skipBytes sq) := by
      rw [atPC,pc,BitVec.add_assoc,BitVec.ofNat_add]
    have acc : u.readReg64 .x19 = b.f := h.kept.x19.trans a.acc
    have cells : u.mem = moved b sq s.mem i := h.mem
    have rd : u.mem.canRead (u.readReg64 (fromReg sq) + u.readReg64 .x9) 8 = true := by
      rw [cells,h.source,h.index]
      exact writeWords_canRead _ _ _ _ _ _ (read ⟨i,hi⟩)
    have wr : u.mem.canWrite (u.readReg64 .x19 + u.readReg64 .x9) 8 = true := by
      rw [cells,acc,h.index,moved,BlsFp12Conjugate.copyWords,writeWords_canWrite]
      exact write ⟨i,hi⟩
    obtain ⟨ml,ol,mp,_,_,_,_,events⟩ := move_word sq u ⟨i,hi⟩ h.index rd wr
    have mlive := ml.trans (h.live.trans live)
    have front := fragment_exact (earlier.keeps_code load) body sitePC mlive
    have branch : (runDecoded (copyBody sq) u).pc = base + BitVec.ofNat 64 (site+skipBytes sq+16) := by
      rw [mp,sitePC,BitVec.add_assoc];simp only [BitVec.ofNat_add]
    have back := wrapper_step branch small mlive ((earlier.append front).keeps_code load)
      jump (.localStep (by decide)) (ol.trans (h.live.trans live))
    have last := front.append back
    rw [events,atPC,h.stack,h.source,acc,h.index] at last
    rw [moving_succ,transferTrace,moveSeries,← List.append_assoc]
    exact earlier.append last

#print axioms transfer_length
#print axioms transfer_replay

end Crypto.BlsMillerLoop.ARM64
