import Proofs.BlsG2Mul.X86StandardLoop
import Proofs.BlsG2Mul.X86StandardBoundaryReplay

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 19000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open EthLib.Cryptography.Bls (G1)
variable [BlsG2Double.X86_64.FeatureProfile]

variable {base : Val} {c d : Invocation base} {s : Cpu}

theorem saved_eq (s : Cpu) : saved s = entrySaved s := by
  change Region.mk (saved s).base 48 = _
  rw [saved_base]
  rfl

def captured (s : Cpu) := execute capture s
def first (s : Cpu) := execute seedCounter (InitSite.start.done (captured s))
def startEvents (s : Cpu) :=
  (parentTrace capture s ++ InitSite.start.events (captured s)) ++
    parentTrace seedCounter (InitSite.start.done (captured s))

theorem capture_start (c : Invocation base) :
    Path c.cpu c.authority c.cpu (parentTrace capture c.cpu) (captured c.cpu) ∧
      Active c (captured c.cpu) ∧ (captured c.cpu).rip = base+26#64 := by
  have write (p : Val) (hit : (entrySaved c.cpu).Contains p) :=
    c.writeStack p (c.saved_inside p (by rw [saved_eq];exact hit))
  have valid := c.saved_valid
  rw [saved_eq] at valid
  have path := capture_replay _ c.pc c.live (current c).code ⟨c.access.code,c.wx⟩ valid write
  have h := capture_effect c.cpu c.live
  refine ⟨Path.wrapper (c := c) path,⟨(current c).advance h.live ?_,h.stack,h.out,h.scalar,h.point,
    fun p _ => by rw [captured,h.memory]⟩,h.pc.trans (congrArg (· + 26#64) c.pc)⟩
  intro p hp
  have away := caller_outside_delta _ valid p
    (fun hit => hp (.inr (c.saved_inside _ (by rw [saved_eq]; exact hit))))
  have same := frame_saved_outside .entry c.cpu p away
  rw [frame_saved_memory] at same
  rw [captured,h.memory]
  simp only [byteView,Arm64.Memory.ofFn,same]

theorem Active.seed (a : Active c s) (ip : s.rip = base+326#64) (zero : Holds (byteView s.mem) (work c.cpu) G1.zero) :
    Path c.cpu c.authority s (parentTrace seedCounter s) (execute seedCounter s) ∧
    LoopState c (execute seedCounter s) 256 G1.zero := by
  have path := seed_replay _ ip a.live a.code ⟨c.access.code,c.wx⟩
  refine ⟨Path.wrapper (c := c) path,?_⟩
  rw [seed_counter_state _ a.live]
  refine ⟨⟨⟨a.live,a.outside⟩,?_,?_,?_,?_,a.slots⟩,?_,?_,zero⟩
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans a.sp
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans a.res
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans a.key
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans a.src
  · change s.rip + 6#64 = _
    rw [ip,BitVec.add_assoc]
    rfl
  · simp only [Regs.get_set_same]
    rfl

structure Start (c : Invocation base) : Prop where
  path : Path c.cpu c.authority c.cpu (startEvents c.cpu) (first c.cpu)
  ready : LoopState c (first c.cpu) 256 G1.zero
  initialized : InitStep c .start (captured c.cpu)

attribute [local irreducible] captured InitSite.done execute

theorem start (c : Invocation base) : Start c := by
  obtain ⟨path,a,ip⟩ := capture_start c
  have h := a.initialize .start ip
  obtain ⟨step,ready⟩ := h.active.seed h.pc h.value
  exact ⟨(path.append h.run).append step,ready,h⟩

theorem start_public (a : Start c) (b : Start d) (same : Same c.cpu d.cpu) :
    startEvents c.cpu = startEvents d.cpu := by
  obtain ⟨_,x,px⟩ := capture_start c
  obtain ⟨_,y,py⟩ := capture_start d
  have head := capture_public _ _ c.live d.live (c.pc.trans d.pc.symm) same.stack
  have middle := InitSite.start.events_public (s := captured c.cpu) (t := captured d.cpu)
    ⟨x.live,y.live,px.trans py.symm,x.stack_eq y same⟩
  have seed {s t : Cpu} (pc : s.rip = t.rip) : parentTrace seedCounter s = parentTrace seedCounter t := by
    change [(s.rip,seedCounter[0]!,[])] = [(t.rip,seedCounter[0]!,[])]
    rw [pc]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) head middle) (seed (a.initialized.pc.trans b.initialized.pc.symm))

theorem Active.finish (a : Active c s) (ip : s.rip = base+1085#64) :
    Path c.cpu c.authority s (parentTrace restoreCaller s) (execute restoreCaller s) ∧
      Returned c.cpu s (execute restoreCaller s) := by
  have valid := c.saved_valid
  have slots := a.slots
  rw [saved_eq] at valid slots
  have link : s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro i
    have hit := caller_region_contains_offset _ c.linkValid _ i.isLt
    exact a.outside _ (fun h => h.elim (fun out => c.outLink _ ⟨out,hit⟩) (fun st => c.stackLink _ ⟨st,hit⟩))
  obtain ⟨path,h⟩ := restore_replay c.cpu s ip a.code ⟨c.access.code,c.wx⟩
    ⟨a.sp,a.live,c.returnCanonical,link,valid,slots⟩ (by
      intro i hi
      have addr : s.regs.get .rsp+584#64 = (saved c.cpu).base := by
        rw [a.sp,work,saved_base]
        bv_omega
      rw [addr]
      by_cases inside : i < 48
      · exact c.readStack _ (c.saved_inside _ (caller_region_contains_offset _ c.saved_valid _ inside))
      · have next : (saved c.cpu).base+BitVec.ofNat 64 i =
            (linkRegion c.cpu).base+BitVec.ofNat 64 (i-48) := by
          rw [saved_base,show i = 48+(i-48) by omega,BitVec.ofNat_add]
          change c.cpu.regs.get .rsp - 48#64 + (48#64 + _) = c.cpu.regs.get .rsp + _
          rw [← BitVec.add_assoc,BitVec.sub_add_cancel]
          simp
        rw [next]
        exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change _ < 8; omega)))
  exact ⟨Path.wrapper (c := c) path,h⟩

#print axioms start
#print axioms Active.finish
end Crypto.BlsG2Mul.Standard.X86_64
