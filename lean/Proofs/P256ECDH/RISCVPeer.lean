import Proofs.P256ECDH.RISCVLoadResources
import Proofs.P256ECDH.RISCVLoadResult

namespace Crypto.P256.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations scalar)
open Crypto.P256.PointLoad.RISCV64 (Resources inputAt outputAt stackAt)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.P256.PointAdd.RISCV64 (pointAt residues)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16500

structure Branch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 10 = 0#64 then 4#64 else 692#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem branch (s : CPU) : Branch s (execute peerGate s) := by
  by_cases h : s.regs[10] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [peerGate,execute,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h,BitVec.add_assoc]

structure PeerResult (base : Addr) (s t : CPU) : Prop where
  input : t.reg 9#5 = s.reg 11#5
  output : t.reg 18#5 = s.reg 12#5
  sp : t.reg 2#5 = s.reg 2#5 - 400#64
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p
  spills : ∀ p, (PointMul.RISCV64.saved s).Contains p → t.mem.cells p = (saved s).mem.cells p
  value : match basePoint (initialKey s) with
    | none => t.pc = base + 734#64 ∧ t.reg 10#5 = 5#64
    | some q => t.pc = base + 46#64 ∧ pointAt t ((frame s).base + 1024#64) = residues q

theorem PeerResult.words {base : Addr} {s t : CPU} (c : Initial base s)
    (h : PeerResult base s t) (i : Fin 13) :
    t.mem.read64 ((PointMul.RISCV64.saved s).base + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
  have valid : (PointMul.RISCV64.saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.memoryRead.valid (by change 1384 ≤ 1392; decide)
  have eq := read_word_on valid h.spills (8 * i.val) (by change 8 * i.val + 8 ≤ 104; have := i.isLt; omega)
  rw [(save_effect s).memory] at eq
  exact eq.trans (writeWords_word _ _ _ _ _ i.isLt (by decide))

def peerEvents (s : CPU) (events : List (List Access)) (t : CPU) :=
  (observations entryCode s ++ events) ++ observations peerGate t

theorem peer_run {base : Addr} {s t : CPU} (c : Initial base s) {events}
    (run : Replay (imagesAt base) (loadStart s) events t)
    (r : LoadedPeer (loadBase base) (loadStart s) t) :
    Replay (imagesAt base) s (peerEvents s events t) (execute peerGate t) ∧
    PeerResult base s (execute peerGate t) ∧ t.pc = base + 42#64 := by
  have e := load_started c
  have path := (start_replay c).append run
  have pc := r.pc.trans e.link
  have g : DataGrants peerGate t := ⟨rfl,trivial⟩
  have gate := fragment_replay (peer_checked base) pc (path.keeps_code c.loaded)
    (path.keeps_exec (c.executable .main)) g
  have k := branch t
  have reg (i : Crypto.RISCV64.Reg) : (execute peerGate t).reg i = t.reg i := by
    simp only [CPU.reg,k.regs]
  have outside := r.frame
  change ∀ p, ¬((outputAt (loadStart s)).Contains p ∨ (stackAt (loadStart s)).Contains p) →
    t.mem.cells p = (loadStart s).mem.cells p at outside
  obtain ⟨fr,dst,_,_⟩ := load_regions c
  rw [fr,dst,e.mem] at outside
  have fit1 : 720 + 272 ≤ (frame s).bytes := by change 992 ≤ 1392; decide
  have fit2 : 1024 + 96 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have fit3 : 1280 + 104 ≤ (frame s).bytes := by change 1384 ≤ 1392; decide
  refine ⟨path.append gate,⟨(reg _).trans ((r.restored 2).trans e.input),
    (reg _).trans ((r.restored 3).trans e.output),(reg _).trans (r.stack.trans e.sp),?_,?_,?_⟩,pc⟩
  · intro p away
    rw [k.mem]
    exact (outside p (fun h => away (h.elim (regionSlice_inside _ _ _ c.memoryRead.valid fit2 p)
      (regionSlice_inside _ _ _ c.memoryRead.valid fit1 p)))).trans (saved_outside c p away)
  · intro p spill
    rw [saved_slice] at spill
    rw [k.mem]
    apply outside
    rintro (h|h)
    · exact regionSlices_disjoint _ 1024 96 _ _ c.memoryRead.valid (by decide) fit3 p ⟨h,spill⟩
    · exact regionSlices_disjoint _ 720 272 _ _ c.memoryRead.valid (by decide) fit3 p ⟨h,spill⟩
  · have h := r.value
    rw [key_same c,dst] at h
    cases hp : basePoint (initialKey s) with
    | none =>
      rw [hp] at h
      change t.reg 10 = 5#64 at h
      exact ⟨by rw [k.pc,pc,h]; simp [BitVec.add_assoc],(reg _).trans h⟩
    | some q =>
      rw [hp] at h
      dsimp only at h
      refine ⟨by rw [k.pc,pc,h.1]; simp [BitVec.add_assoc],?_⟩
      unfold pointAt
      rw [k.mem]
      exact h.2

end Crypto.P256.ECDH.RISCV64
