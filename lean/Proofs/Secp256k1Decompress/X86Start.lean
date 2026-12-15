import Proofs.Secp256k1Decompress.X86Saved
import Proofs.Secp256k1Decompress.X86Block
import Proofs.Poly1305.X86BlocksFrameAccess

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted dataEvents dataEvents_append data_grants_of_events
  pushData push_observations localAccesses execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)
open Crypto.ChaCha20.X86_64 (fromReg)


def prologue := enter ++ setup
def dispatch (s : Cpu) := execute prologue s

structure Setup (s t : Cpu) : Prop where
  output : t.regs.get .rbp = s.regs.get .rsi
  input : t.regs.get .rdi = s.regs.get .rdi
  target : t.regs.get .rsi = s.regs.get .rsp
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 12#64
  live : t.ms = none

private def afterMove (s : Cpu) (dst src : GPR) : Cpu :=
  {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64}

private theorem setup_move (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s = afterMove s dst src := by
  simp [afterMove, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

theorem setup_effect (s : Cpu) (live : s.ms = none) : Setup s (execute setup s) := by
  simp only [setup, execute, List.foldl_cons, List.foldl_nil]
  rw [setup_move s _ _ live,setup_move (afterMove s .rbx .rdi) _ _ live,
      setup_move (afterMove (afterMove s .rbx .rdi) .rbp .rsi) _ _ live,
      setup_move (afterMove (afterMove (afterMove s .rbx .rdi) .rbp .rsi) .rsi .rsp) _ _ live]
  constructor <;> simp (config := {decide := true}) [afterMove,Regs.get_set_ne,BitVec.add_assoc,live]

theorem Invocation.dispatched {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) : Setup (opened s) (dispatch s) := by
  unfold dispatch prologue
  rw [execute_append]
  exact setup_effect (opened s) c.saved.live

theorem prologue_checked : checkFragment 0 prologue = true := by decide +kernel

theorem Invocation.prologue_events {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    dataEvents prologue s = some (pushData saveSlots (s.regs.get .rsp)) := by
  have enterEvents : dataEvents enter s = some (pushData saveSlots (s.regs.get .rsp)) := by
    unfold enter Crypto.Poly1305.X86_64.callerEnter
    rw [dataEvents_append, push_observations _ _ c.live]
    rfl
  have setupEvents : ∀ state, dataEvents setup state = some [] := fun _ => rfl
  rw [prologue,dataEvents_append,enterEvents,setupEvents]
  rfl

theorem Invocation.start_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Crypto.Poly1305.X86_64.DataGrants a prologue s := by
  apply data_grants_of_events c.prologue_events
  intro access member
  let positions : List Nat := [680,672,664,656,648,640]
  have actual : pushData saveSlots (s.regs.get .rsp) =
      positions.map (fun offset => ⟨true, (stackBuffer s).base + BitVec.ofNat 64 offset, 8⟩) := by
    simp [positions,pushData,saveSlots,Crypto.Poly1305.X86_64.writeWord,stackBuffer,stackRegion,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceAdd]
  rw [actual] at member
  obtain ⟨offset,inside,rfl⟩ := List.mem_map.mp member
  have bounded : ∀ k ∈ positions, k + 8 ≤ 688 := by decide +kernel
  exact checked_access true c.stackWrite.extent c.stackWrite.write offset 8 (bounded offset inside)

def startTrace (s : Cpu) := parentTrace prologue s

theorem Invocation.start_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    LinkedReplay (family base) a s (startTrace s) (dispatch s) := by
  have pc : s.rip = base + BitVec.ofNat 64 0 := by rw [c.pc]; simp
  exact c.block (.nil _) prologue_checked (by decide +kernel) pc c.start_grants c.dispatched.live

end Crypto.Secp256k1.Decompress.X86_64
