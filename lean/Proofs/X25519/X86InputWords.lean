import Proofs.X25519.X86Entry
import Proofs.X25519.X86FieldImage

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.Ed25519.Freeze.X86_64 (btr63)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords)

private abbrev View (s : Cpu) : Regs × Mem × Val × Option MsErr := (s.regs, s.mem, s.rip, s.ms)

private theorem write_other (m : Mem) (dest source value : Val)
    (away : ∀ i : Fin 8, 8 ≤ (source + BitVec.ofNat 64 i.val - dest).toNat) :
    (m.writeSize .q dest value).readSize .q source = m.readSize .q source := by
  rw [byteView_read64, byteView_read64, byteView_write64]
  apply read64_eq_of_cells
  intro j
  have unchanged := writeWords_outside (byteView m) dest (fun _ => value) 1
    (source + BitVec.ofNat 64 j.val) (away j)
  simpa [writeWords] using unchanged

private theorem store_output_arg (s : Cpu) (live : s.ms = none) :
    step saveDestination s = {s with
      regs := s.regs.set .rbp (s.regs.get .rdx)
      rip := s.rip + 3} := by
  rw [saveDestination, Crypto.Poly1305.X86_64.step_mov s _ _ _ live rfl rfl]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, qMask]

private theorem scalarLow (s : Cpu) (live : s.ms = none) :
    View (execute [loadWord .rax .rdi 0 3, clampLow, saveWord .rsp 0 .rax 4] s) =
      (s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi) &&& 0xfffffffffffffff8#64),
        s.mem.writeSize .q (s.regs.get .rsp) (s.mem.readSize .q (s.regs.get .rdi) &&& 0xfffffffffffffff8#64),
        s.rip + 11#64, none) := by
  let a := step (loadWord .rax .rdi 0 3) s
  let b := step clampLow a
  have load := load_qword s .rax .rdi 0 3 live
  have awake : a.ms = none := (congrArg Cpu.ms load).trans live
  have reduce := clamp_low a awake
  have bLive : b.ms = none := congrArg (fun v => v.2.2.2) reduce
  have bRegs : b.regs = a.regs.set .rax (a.regs.get .rax &&& 0xfffffffffffffff8#64) := congrArg Prod.fst reduce
  have bMem : b.mem = a.mem := congrArg (fun v => v.2.1) reduce
  have bPC : b.rip = a.rip + 4 := congrArg (fun v => v.2.2.1) reduce
  change View (step (saveWord .rsp 0 .rax 4) b) = _
  rw [store_qword b .rsp 0 .rax 4 bLive]
  change (b.regs, b.mem.writeSize .q (b.regs.get .rsp + 0) (b.regs.get .rax), b.rip + 4, b.ms) = _
  rw [bRegs, bMem, bPC, bLive]
  dsimp only [a]
  rw [load]
  simp (config := {decide := true}) [Regs.set_set_same, Regs.get_set_same, Regs.get_set_ne, live,
    BitVec.add_zero, BitVec.add_assoc]

private theorem scalarMiddle (s : Cpu) (live : s.ms = none) (off : Val) :
    View (execute [loadWord .rax .rdi off 4, saveWord .rsp off .rax 5] s) =
      (s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi + off)),
        s.mem.writeSize .q (s.regs.get .rsp + off) (s.mem.readSize .q (s.regs.get .rdi + off)),
        s.rip + 9#64, none) := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [load_qword _ _ _ _ _ live, store_qword _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]

private theorem scalarHigh (s : Cpu) (live : s.ms = none) :
    let high := (s.mem.readSize .q (s.regs.get .rdi + 24) &&& 0x7fffffffffffffff#64) ||| 0x4000000000000000#64
    View (execute [loadWord .rax .rdi 24 4, btr63 .rax, setHigh, saveWord .rsp 24 .rax 5] s) =
      (s.regs.set .rax high, s.mem.writeSize .q (s.regs.get .rsp + 24) high, s.rip + 19#64, none) := by
  let a := step (loadWord .rax .rdi 24 4) s
  let b := step (btr63 .rax) a
  let c := step setHigh b
  have load := load_qword s .rax .rdi 24 4 live
  have aLive : a.ms = none := (congrArg Cpu.ms load).trans live
  have first := clear_high a aLive
  have bLive : b.ms = none := congrArg (fun v => v.2.2.2) first
  have second := clamp_high b bLive
  have cLive : c.ms = none := congrArg (fun v => v.2.2.2) second
  have cRegs : c.regs = b.regs.set .rax (b.regs.get .rax ||| 0x4000000000000000#64) := congrArg Prod.fst second
  have cMem : c.mem = b.mem := congrArg (fun v => v.2.1) second
  have cPC : c.rip = b.rip + 5 := congrArg (fun v => v.2.2.1) second
  have bRegs : b.regs = a.regs.set .rax (a.regs.get .rax &&& 0x7fffffffffffffff#64) := congrArg Prod.fst first
  have bMem : b.mem = a.mem := congrArg (fun v => v.2.1) first
  have bPC : b.rip = a.rip + 5 := congrArg (fun v => v.2.2.1) first
  change View (step (saveWord .rsp 24 .rax 5) c) = _
  rw [store_qword c .rsp 24 .rax 5 cLive]
  change (c.regs, c.mem.writeSize .q (c.regs.get .rsp + 24) (c.regs.get .rax), c.rip + 5, c.ms) = _
  rw [cRegs, cMem, cPC, cLive, bRegs, bMem, bPC]
  dsimp only [a]
  rw [load]
  simp (config := {decide := true}) [Regs.set_set_same, Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]

def SourceOutside (source stack : Val) : Prop :=
  ∀ (i j : Fin 4) (k : Fin 8),
    8 ≤ (source + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val -
      (stack + BitVec.ofNat 64 (8 * j.val))).toNat

structure ScalarEntryEffect (s out : Cpu) : Prop where
  memory : byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rsp)
    (clampWords (memoryWords s (s.regs.get .rdi)))
  stack : out.regs.get .rsp = s.regs.get .rsp
  coordinate : out.regs.get .rsi = s.regs.get .rsi
  destination : out.regs.get .rbp = s.regs.get .rdx
  pc : out.rip = s.rip + 51#64
  live : out.ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem scalar_entry (s : Cpu) (live : s.ms = none)
    (source : SourceOutside (s.regs.get .rdi) (s.regs.get .rsp)) :
    ScalarEntryEffect s (execute loadScalar s) := by
  let front := step saveDestination s
  let low := execute [loadWord .rax .rdi 0 3, clampLow, saveWord .rsp 0 .rax 4] front
  let mid := execute [loadWord .rax .rdi 8 4, saveWord .rsp 8 .rax 5] low
  let mid2 := execute [loadWord .rax .rdi 16 4, saveWord .rsp 16 .rax 5] mid
  let out := execute [loadWord .rax .rdi 24 4, btr63 .rax, setHigh, saveWord .rsp 24 .rax 5] mid2
  have frontState := store_output_arg s live
  have frontLive : front.ms = none := (congrArg Cpu.ms frontState).trans live
  have lowState := scalarLow front frontLive
  have lowLive : low.ms = none := congrArg (fun v => v.2.2.2) lowState
  have midState := scalarMiddle low lowLive 8
  have midLive : mid.ms = none := congrArg (fun v => v.2.2.2) midState
  have mid2State := scalarMiddle mid midLive 16
  have mid2Live : mid2.ms = none := congrArg (fun v => v.2.2.2) mid2State
  have highState := scalarHigh mid2 mid2Live
  have regs0 : front.regs = s.regs.set .rbp (s.regs.get .rdx) := congrArg Cpu.regs frontState
  have reg1 : low.regs = _ := congrArg Prod.fst lowState
  have reg2 : mid.regs = _ := congrArg Prod.fst midState
  have reg3 : mid2.regs = _ := congrArg Prod.fst mid2State
  have reg4 : out.regs = _ := congrArg Prod.fst highState
  have mem0 := congrArg Cpu.mem frontState
  change front.mem = s.mem at mem0
  have mem1 : low.mem = _ := congrArg (fun v => v.2.1) lowState
  have mem2 : mid.mem = _ := congrArg (fun v => v.2.1) midState
  have mem3 : mid2.mem = _ := congrArg (fun v => v.2.1) mid2State
  have mem4 : out.mem = _ := congrArg (fun v => v.2.1) highState
  have pc0 : front.rip = s.rip + 3 := congrArg Cpu.rip frontState
  have pc1 : low.rip = front.rip + 11#64 := congrArg (fun v => v.2.2.1) lowState
  have pc2 : mid.rip = low.rip + 9#64 := congrArg (fun v => v.2.2.1) midState
  have pc3 : mid2.rip = mid.rip + 9#64 := congrArg (fun v => v.2.2.1) mid2State
  have pc4 : out.rip = mid2.rip + 19#64 := congrArg (fun v => v.2.2.1) highState
  have lower (i j : Fin 4) (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * j.val)) v).readSize .q
          (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
        m.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) :=
    write_other _ _ _ _ (source i j)
  have apart10 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp) v).readSize .q (s.regs.get .rdi + 8) =
        m.readSize .q (s.regs.get .rdi + 8) := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using lower 1 0 m v
  have apart20 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp) v).readSize .q (s.regs.get .rdi + 16) =
        m.readSize .q (s.regs.get .rdi + 16) := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using lower 2 0 m v
  have apart21 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp + 8) v).readSize .q (s.regs.get .rdi + 16) =
        m.readSize .q (s.regs.get .rdi + 16) := lower 2 1 m v
  have apart30 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp) v).readSize .q (s.regs.get .rdi + 24) =
        m.readSize .q (s.regs.get .rdi + 24) := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using lower 3 0 m v
  have apart31 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp + 8) v).readSize .q (s.regs.get .rdi + 24) =
        m.readSize .q (s.regs.get .rdi + 24) := lower 3 1 m v
  have apart32 (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.get .rsp + 16) v).readSize .q (s.regs.get .rdi + 24) =
        m.readSize .q (s.regs.get .rdi + 24) := lower 3 2 m v
  change ScalarEntryEffect s out
  refine ⟨?_, ?_, ?_, ?_, ?_, congrArg (fun v => v.2.2.2) highState⟩
  · rw [mem4, mem3, mem2, mem1, mem0, reg3, reg2, reg1, regs0]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, clampWords, memoryWords,
      byteView_write64, storeWords]
    rw [apart10, apart21, apart20, apart32, apart31, apart30]
  · rw [reg4, reg3, reg2, reg1, regs0]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  · rw [reg4, reg3, reg2, reg1, regs0]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  · rw [reg4, reg3, reg2, reg1, regs0]
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same]
  · rw [pc4, pc3, pc2, pc1, pc0, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.X25519.Ladder.X86_64
