import Proofs.X25519.X86InputWords

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.Ed25519.Freeze.X86_64 (btr63)

private abbrev View (s : Cpu) : Regs × Mem × Val × Option MsErr :=
  (s.regs, s.mem, s.rip, s.ms)

def coordinateLimb (high : Bool) (src dst copy : Val) (length : Nat) : List Instr :=
  [loadWord .rax .rsi src length] ++ (if high then [btr63 .rax] else []) ++
    [saveWord .rsp dst .rax 5, saveWord .rsp copy .rax 8]

theorem coordinate_parts :
    loadCoordinate =
      coordinateLimb false 0 32 128 3 ++ coordinateLimb false 8 40 136 4 ++
      coordinateLimb false 16 48 144 4 ++ coordinateLimb true 24 56 152 4 := rfl

private theorem coordinate_store_pair (s : Cpu) (live : s.ms = none) (dst copy : Val) :
    View (execute [saveWord .rsp dst .rax 5, saveWord .rsp copy .rax 8] s) =
      (s.regs, (s.mem.writeSize .q (s.regs.get .rsp + dst) (s.regs.get .rax)).writeSize .q
        (s.regs.get .rsp + copy) (s.regs.get .rax), s.rip + 13#64, none) := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [store_qword _ _ _ _ _ live, store_qword _ _ _ _ _ (by exact live)]
  simp [live, BitVec.add_assoc]

theorem coordinate_limb (s : Cpu) (live : s.ms = none) (high : Bool) (src dst copy : Val)
    (length : Nat) :
    let raw := s.mem.readSize .q (s.regs.get .rsi + src)
    let word := if high then raw &&& 0x7fffffffffffffff#64 else raw
    View (execute (coordinateLimb high src dst copy length) s) =
      (s.regs.set .rax word,
        (s.mem.writeSize .q (s.regs.get .rsp + dst) word).writeSize .q (s.regs.get .rsp + copy) word,
        s.rip + BitVec.ofNat 64 (length + (if high then 18 else 13)), none) := by
  let loaded := step (loadWord .rax .rsi src length) s
  have load := load_qword s .rax .rsi src length live
  have awake : loaded.ms = none := (congrArg Cpu.ms load).trans live
  cases high
  · change View (execute [saveWord .rsp dst .rax 5, saveWord .rsp copy .rax 8] loaded) = _
    rw [coordinate_store_pair _ awake]
    dsimp only [loaded]
    rw [load]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.ofNat_add]
  · let masked := step (btr63 .rax) loaded
    have cleared := clear_high loaded awake
    have ms : masked.ms = none := congrArg (fun v => v.2.2.2) cleared
    have regs : masked.regs = loaded.regs.set .rax (loaded.regs.get .rax &&& 0x7fffffffffffffff#64) :=
      congrArg Prod.fst cleared
    have mem : masked.mem = loaded.mem := congrArg (fun v => v.2.1) cleared
    have pc : masked.rip = loaded.rip + 5 := congrArg (fun v => v.2.2.1) cleared
    change View (execute [saveWord .rsp dst .rax 5, saveWord .rsp copy .rax 8] masked) = _
    rw [coordinate_store_pair _ ms, regs, mem, pc]
    dsimp only [loaded]
    rw [load]
    simp (config := {decide := true}) [Regs.set_set_same, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_assoc, BitVec.ofNat_add]

end Crypto.X25519.Ladder.X86_64
