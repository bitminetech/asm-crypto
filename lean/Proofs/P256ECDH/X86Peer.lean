import Proofs.P256ECDH.X86LoadResult
import Proofs.P256ECDH.X86PeerGate
import Proofs.P256ECDH.X86Accepted

namespace Crypto.P256.ECDH.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event savedReg byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (Resources inputAt outputAt stackAt view_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.P256.PointAdd.X86_64 (pointAt residues)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

structure PeerResult (base : Val) (s t : Cpu) : Prop where
  input : t.regs.get .rbx = s.regs.get .rsi
  output : t.regs.get .rbp = s.regs.get .rdx
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  live : t.ms = none
  outside : ∀ p, ¬(frame s).Contains p → t.mem.read p = s.mem.read p
  held : ∀ p, (spills s).Contains p → t.mem.read p = (framed s).mem.read p
  value : match basePoint (initialKey s) with
    | none => t.rip = base + 282#64 ∧ t.regs.get .rax = 5#64
    | some q => t.rip = base + 48#64 ∧ pointAt t ((frame s).base + 952#64) = residues q

theorem PeerResult.saved {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (h : PeerResult base s t) (i : Fin 6) :
    t.mem.readSize .q ((spills s).base + BitVec.ofNat 64 (8 * (5 - i.val))) = s.regs.get (savedReg i) := by
  have v := regionSlice_valid (frame s) 1216 48 c.stackRead.valid (by change 1264 ≤ 1264; decide)
  have words := read_word_on v (fun p hp => view_cells _ _ p (h.held p hp))
    (8 * (5 - i.val)) (by change 8 * (5 - i.val) + 8 ≤ 48; have := i.isLt; omega)
  simp only [← byteView_read64] at words
  change t.mem.readSize .q ((spills s).base + BitVec.ofNat 64 (8 * (5 - i.val))) =
    (framed s).mem.readSize .q ((spills s).base + BitVec.ofNat 64 (8 * (5 - i.val))) at words
  rw [words, (framed_effect s c.live).memory, ← frame_saved_memory .entry s, spills_base]
  exact frame_saved_word .entry s i

def peerEvents (s : Cpu) (events : List Event) (t : Cpu) :=
  (startEvents s ++ events) ++ parentTrace peerGate t

theorem peer_run {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (place : Placement base a s) {events}
    (run : LinkedReplay (family base) a (loadStart s) events t)
    (r : LoadedPeer (loadBase base) (loadStart s) t) :
    LinkedReplay (family base) a s (peerEvents s events t) (execute peerGate t) ∧
    PeerResult base s (execute peerGate t) ∧ t.rip = base + 39#64 := by
  have e := load_started c place
  have path := (start_replay c).append run
  have pc := r.pc.trans e.link
  have k := branch t r.live (by rw [pc,BitVec.add_assoc]; exact c.rejectTarget)
  have rights := c.executable .main
  have checked : checkFragment 39 peerGate = true := by decide +kernel
  have grants : DataGrants a peerGate t := ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have gate := fragment_replay checked pc (path.keeps_code ⟨rights.code,rights.separate⟩
    (c.code .main)) rights grants k.live
  have outside := r.frame
  have h := r.value
  rw [key_same c e] at h
  generalize loadStart s = u at e outside h r
  obtain ⟨fr,ret,dst,src,tbl⟩ := load_regions e
  change ∀ p, ¬((outputAt u).Contains p ∨ (stackAt u).Contains p) → _ at outside
  rw [fr,dst] at outside
  have fit1 : 672 + 240 ≤ (frame s).bytes := by change 912 ≤ 1264; decide
  have fit2 : 952 + 96 ≤ (frame s).bytes := by change 1048 ≤ 1264; decide
  have fit3 : 1216 + 48 ≤ (frame s).bytes := by change 1264 ≤ 1264; decide
  refine ⟨path.append gate,⟨?_,?_,?_,k.live,?_,?_,?_⟩,pc⟩
  · rw [k.regs]; exact (r.restored 0).trans e.input
  · rw [k.regs]; exact (r.restored 1).trans e.output
  · rw [k.regs,r.stack,e.stack]; bv_omega
  · intro p away
    rw [k.mem]
    exact (outside p (fun near => away (near.elim (regionSlice_inside _ _ _ c.stackRead.valid fit2 p)
      (regionSlice_inside _ _ _ c.stackRead.valid fit1 p)))).trans (read8_of_cell _ (start_outside c e p away))
  · intro p spill
    rw [k.mem]
    apply (outside p ?_).trans
    · exact read8_of_cell _ (start_preserved c e p (fun near =>
        regionSlices_disjoint _ 912 8 _ _ c.stackRead.valid (by decide) fit3 p ⟨near,spill⟩))
    rintro (near|near)
    · exact regionSlices_disjoint _ 952 96 _ _ c.stackRead.valid (by decide) fit3 p ⟨near,spill⟩
    · exact regionSlices_disjoint _ 672 240 _ _ c.stackRead.valid (by decide) fit3 p ⟨near,spill⟩
  · rw [dst] at h
    cases hp : basePoint (initialKey s) with
    | none =>
      rw [hp] at h
      change t.regs.get .rax = 5#64 at h
      exact ⟨by rw [k.pc,pc,h]; simp [BitVec.add_assoc],by rw [k.regs,h]⟩
    | some q =>
      rw [hp] at h
      dsimp only at h
      refine ⟨by rw [k.pc,pc,h.1]; simp [BitVec.add_assoc],?_⟩
      unfold pointAt
      rw [k.mem]
      exact h.2

end Crypto.P256.ECDH.X86_64
