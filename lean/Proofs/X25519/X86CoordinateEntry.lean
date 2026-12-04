import Proofs.X25519.X86Coordinate

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

private theorem execute_append (xs ys : List Instr) (s : Cpu) :
    execute (xs ++ ys) s = execute ys (execute xs s) :=
  List.foldl_append

def CoordinateOutside (s : Cpu) : Prop :=
  ∀ (i j : Fin 4) (k : Fin 8),
    let p := s.regs.get .rsi + BitVec.ofNat 64 (8 * i.val + k.val)
    8 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * j.val))).toNat ∧
    8 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 (128 + 8 * j.val))).toNat

private theorem read_pair (s : Cpu) (i j : Fin 4) (m : Mem) (v : Val) (safe : CoordinateOutside s) :
    let sp := s.regs.get .rsp
    let source := s.regs.get .rsi + BitVec.ofNat 64 (8 * i.val)
    ((m.writeSize .q (sp + BitVec.ofNat 64 (32 + 8 * j.val)) v).writeSize .q
          (sp + BitVec.ofNat 64 (128 + 8 * j.val)) v).readSize .q source =
      m.readSize .q source := by
  intro sp source
  rw [byteView_read64, byteView_read64, byteView_write64, byteView_write64]
  apply read64_eq_of_cells
  intro k
  dsimp only [source, sp]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inner := writeWords_outside (byteView m)
    (s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * j.val)) (fun _ => v) 1 _ (safe i j k).1
  have outer := writeWords_outside ((byteView m).write64 (s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * j.val)) v)
    (s.regs.get .rsp + BitVec.ofNat 64 (128 + 8 * j.val)) (fun _ => v) 1 _ (safe i j k).2
  simp only [writeWords, Nat.reduceMul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at inner outer
  exact outer.trans inner

def coordinateWord (s : Cpu) (i : Fin 4) : Val :=
  let raw := s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * i.val))
  if i.val = 3 then raw &&& 0x7fffffffffffffff#64 else raw

def storeCoordinateWord (sp : Val) (i : Fin 4) (m : Mem) (value : Val) : Mem :=
  (m.writeSize .q (sp + BitVec.ofNat 64 (32 + 8 * i.val)) value).writeSize .q
    (sp + BitVec.ofNat 64 (128 + 8 * i.val)) value

def coordinateMemory (s : Cpu) : Mem :=
  [0, 1, 2, 3].foldl (fun m i => storeCoordinateWord (s.regs.get .rsp) i m (coordinateWord s i)) s.mem

structure CoordinateEntry (s out : Cpu) : Prop where
  memory : out.mem = coordinateMemory s
  registers : out.regs = s.regs.set .rax (coordinateWord s 3)
  pc : out.rip = s.rip + 72#64
  live : out.ms = none

private theorem step_coordinate_word {initial now : Cpu} (i : Fin 4) (live : now.ms = none)
    (sp : now.regs.get .rsp = initial.regs.get .rsp)
    (src : now.regs.get .rsi = initial.regs.get .rsi)
    (read : now.mem.readSize .q (initial.regs.get .rsi + BitVec.ofNat 64 (8 * i.val)) =
      initial.mem.readSize .q (initial.regs.get .rsi + BitVec.ofNat 64 (8 * i.val))) :
    let len := if i.val = 0 then 3 else 4
    let high := i.val == 3
    let out := execute (coordinateLimb high (BitVec.ofNat 64 (8 * i.val))
      (BitVec.ofNat 64 (32 + 8 * i.val)) (BitVec.ofNat 64 (128 + 8 * i.val)) len) now
    out.regs = now.regs.set .rax (coordinateWord initial i) ∧
      out.mem = storeCoordinateWord (initial.regs.get .rsp) i now.mem (coordinateWord initial i) ∧
      out.rip = now.rip + BitVec.ofNat 64 (len + (if high then 18 else 13)) ∧ out.ms = none := by
  intro len high out
  have state := coordinate_limb now live high (BitVec.ofNat 64 (8 * i.val))
    (BitVec.ofNat 64 (32 + 8 * i.val)) (BitVec.ofNat 64 (128 + 8 * i.val)) len
  refine ⟨?_, ?_, congrArg (fun v => v.2.2.1) state, congrArg (fun v => v.2.2.2) state⟩
  · have registers : out.regs = _ := congrArg Prod.fst state
    simpa only [coordinateWord, src, read, high, beq_iff_eq] using registers
  · have memory : out.mem = _ := congrArg (fun v => v.2.1) state
    simpa only [storeCoordinateWord, coordinateWord, sp, src, read, high, beq_iff_eq] using memory

set_option maxHeartbeats 2200000 in
theorem coordinate_entry (s : Cpu) (live : s.ms = none) (safe : CoordinateOutside s) :
    CoordinateEntry s (execute loadCoordinate s) := by
  let a := execute (coordinateLimb false 0 32 128 3) s
  let b := execute (coordinateLimb false 8 40 136 4) a
  let c := execute (coordinateLimb false 16 48 144 4) b
  let d := execute (coordinateLimb true 24 56 152 4) c
  obtain ⟨ra, ma, pa, la⟩ := step_coordinate_word (initial := s) (now := s) 0 live rfl rfl rfl
  change a.regs = _ at ra
  change a.mem = _ at ma
  change a.rip = _ at pa
  change a.ms = none at la
  have keep (t : Cpu) (r : t.regs = s.regs.set .rax (coordinateWord s (0 : Fin 4)) ∨
      t.regs = s.regs.set .rax (coordinateWord s (1 : Fin 4)) ∨
      t.regs = s.regs.set .rax (coordinateWord s (2 : Fin 4))) :
      t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rsi = s.regs.get .rsi := by
    rcases r with r | r | r <;>
      rw [r] <;> simp (config := {decide := true}) [Regs.get_set_ne]
  have preserve (m : Mem) (i j : Fin 4) :
      (storeCoordinateWord (s.regs.get .rsp) j m (coordinateWord s j)).readSize .q
          (s.regs.get .rsi + BitVec.ofNat 64 (8 * i.val)) =
        m.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * i.val)) :=
    read_pair s i j m (coordinateWord s j) safe
  obtain ⟨rb, mb, pb, lb⟩ := step_coordinate_word (initial := s) (now := a) 1 la
    (keep a (Or.inl ra)).1 (keep a (Or.inl ra)).2 (ma.symm ▸ preserve s.mem 1 0)
  change b.regs = _ at rb
  change b.mem = _ at mb
  change b.rip = _ at pb
  change b.ms = none at lb
  rw [ra, Regs.set_set_same] at rb
  obtain ⟨rc, mc, pc, lc⟩ := step_coordinate_word (initial := s) (now := b) 2 lb
    (keep b (Or.inr (Or.inl rb))).1 (keep b (Or.inr (Or.inl rb))).2
    ((mb.symm ▸ preserve a.mem 2 1).trans (ma.symm ▸ preserve s.mem 2 0))
  change c.regs = _ at rc
  change c.mem = _ at mc
  change c.rip = _ at pc
  change c.ms = none at lc
  rw [rb, Regs.set_set_same] at rc
  obtain ⟨rd, md, pd, ld⟩ := step_coordinate_word (initial := s) (now := c) 3 lc
    (keep c (Or.inr (Or.inr rc))).1 (keep c (Or.inr (Or.inr rc))).2
    ((mc.symm ▸ preserve b.mem 3 2).trans
      ((mb.symm ▸ preserve a.mem 3 1).trans (ma.symm ▸ preserve s.mem 3 0)))
  change d.regs = _ at rd
  change d.mem = _ at md
  change d.rip = _ at pd
  change d.ms = none at ld
  rw [rc, Regs.set_set_same] at rd
  rw [coordinate_parts, execute_append, execute_append, execute_append]
  change CoordinateEntry s d
  refine ⟨?_, rd, ?_, ld⟩
  · rw [md, mc, mb, ma]
    rfl
  · rw [pd, pc, pb, pa]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.X25519.Ladder.X86_64
