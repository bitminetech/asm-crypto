import Proofs.P256ECDH.RISCVStart
namespace Crypto.P256.ECDH.RISCV64

open Crypto.P256.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256 (stackRegion_aligned frame_base_end regionSlice regionSlice_inside regionSlice_valid
  regionSlices_disjoint disjoint_subsets)
open Crypto.Poly1305.RISCV64 (aligned_add align_link)

set_option maxRecDepth 17000
set_option maxHeartbeats 900000

open Crypto.P256.PointLoad.RISCV64 (stackAt inputAt outputAt tableAt Resources)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

set_option maxHeartbeats 1600000

theorem resources {base : Addr} {s : CPU} (c : Initial base s) :
    ∃ a : Resources (loadBase base), a.cpu = loadStart s := by
  have run := start_replay c
  have e := load_started c
  obtain ⟨fr,dst,src,tbl⟩ := load_regions c
  generalize loadStart s = u at run e fr dst src ⊢
  have capacity : 400 ≤ (s.reg 2#5).toNat := Nat.le_trans (by decide) c.stackAvailable
  have stack : (u.reg 2).toNat % 16 = 0 := by
    rw [e.sp]
    exact stackRegion_aligned _ 400 c.stackAligned (by decide) capacity
  have stack8 : (u.reg 2).toNat % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero stack))
  have frFit : 720 + 272 ≤ (frame s).bytes := by change 992 ≤ 1392; decide
  have oFit : 1024 + 96 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have tabFit : 0 + 304 ≤ (constants base).bytes := by change 304 ≤ 336; decide
  have tabBase : (tableAt (loadBase base)).base = (constants base).base := by
    rw [tbl]
    change (constants base).base + 0#64 = _
    rw [BitVec.add_zero]
  have held q (inside : (constants base).Contains q) : u.mem.cells q = s.mem.cells q := by
    rw [e.mem]
    exact saved_outside c _ (fun near => c.frameTable q ⟨near,inside⟩)
  have lit (off : Nat) (fits : off + 32 ≤ 336) :
      readLimbs u.mem ((constants base).base + BitVec.ofNat 64 off) =
        readLimbs s.mem ((constants base).base + BitVec.ofNat 64 off) :=
    read_limbs_on c.tableRead.valid held off fits
  have prime := lit 0 (by decide)
  change readLimbs u.mem ((constants base).base + 0#64) =
    readLimbs s.mem ((constants base).base + 0#64) at prime
  rw [BitVec.add_zero] at prime
  have inverse := read_word_on c.tableRead.valid held 32 (by change 40 ≤ 336; decide)
  have ex (i : PointLoad.RISCV64.Image) :
      u.mem.canExec (i.address (loadBase base)) (byteLength i.bytes + 2) = true := by
    simpa only [Arm64.Memory.canExec, allPerm_eq_of_perm run.keeps_permissions] using c.loadExec i
  refine ⟨{ cpu := u
            entry := e.pc
            image := ⟨fun i => (run.keeps_code c.loaded).bytes (.load i),ex⟩
            placement := fun i => ⟨(c.loadPlacement i).window,ex i,(c.loadPlacement i).packed⟩
            codeAligned := ?_
            stackAvailable := ?_
            stackAligned := stack
            returnAligned := ?_
            inputAligned := by rw [src]; exact c.peerAligned
            outputAligned := ?_
            tableAligned := by rw [tabBase]; exact c.tableAligned
            inputValid := by rw [src]; exact c.peerRead.valid
            outputValid := by rw [dst]; exact regionSlice_valid _ _ _ c.memoryRead.valid oFit
            tableValid := by rw [tbl]; exact regionSlice_valid _ _ _ c.tableRead.valid tabFit
            stackOutput := by rw [fr,dst]; exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid (by decide) oFit
            separated := ?_
            readInput := ?_
            readOutput := by rw [dst]; exact (replay_read_slice run c.memoryRead _ _ oFit).read
            readStack := by rw [fr]; exact (replay_read_slice run c.memoryRead _ _ frFit).read
            readConstants := by rw [tbl]; exact (replay_read_slice run c.tableRead _ _ tabFit).read
            writeOutput := by rw [dst]; exact (replay_write_slice run c.memoryWrite _ _ oFit).write
            writeStack := by rw [fr]; exact (replay_write_slice run c.memoryWrite _ _ frFit).write
            prime := by rw [tabBase]; exact prime.trans c.prime
            inverse := by rw [tabBase]; exact inverse.trans c.inverse
            one := by rw [tabBase]; exact (lit 40 (by decide)).trans c.one
            encoding := by rw [tabBase]; exact (lit 72 (by decide)).trans c.encoding
            coefficient := by rw [tabBase]; exact (lit 272 (by decide)).trans c.coefficient },rfl⟩
  · unfold loadBase
    rw [BitVec.toNat_add]
    change (base.toNat + 5680) % 2 ^ 64 % 2 = 0
    have := c.codeAligned
    omega
  · have bound := frame_base_end (s.reg 2#5) 400 capacity
    change (s.reg 2 - 400#64).toNat + 400 = (s.reg 2).toNat at bound
    rw [e.sp]
    have h : 1392 ≤ (s.reg 2).toNat := c.stackAvailable
    omega
  · rw [e.link,BitVec.toNat_add]
    change (base.toNat + 42) % 2 ^ 64 % 2 = 0
    have := c.codeAligned
    omega
  · change (u.reg 11).toNat % 8 = 0
    rw [e.target,← e.sp]
    exact aligned_add _ _ stack8 (by decide)
  · intro p exclusive shared
    change (outputAt _).Contains _ ∨ (stackAt _).Contains _ at exclusive
    rw [dst,fr] at exclusive
    have inside := exclusive.elim (regionSlice_inside _ _ _ c.memoryRead.valid oFit p)
      (regionSlice_inside _ _ _ c.memoryRead.valid frFit p)
    rcases shared with ⟨i,h⟩|h|h
    · exact c.loadSeparate i p ⟨inside,h⟩
    · rw [tbl] at h
      exact c.frameTable p ⟨inside,regionSlice_inside _ _ _ c.tableRead.valid tabFit p h⟩
    · rw [src] at h
      exact c.framePeer p ⟨inside,h⟩
  · rw [src]
    intro p hp
    have allowed : (Access.read p .byte).permitted s.mem = true := by
      simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using c.peerRead.read p hp
    simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using run.keeps_access _ allowed

end Crypto.P256.ECDH.RISCV64
