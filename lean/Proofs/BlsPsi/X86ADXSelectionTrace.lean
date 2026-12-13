import Proofs.BlsPsi.X86ADXScanMany
import Proofs.BlsPsi.X86ADXDispatch
import Proofs.BlsPsi.X86ADXSelectMany

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2 (finiteMask)
open Crypto.BlsPsi2.X86_64 (xorReg andReg advanceReg xor_effect and_effect)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86Memory (load store source read_step write_step)
open Crypto.BlsPsi2.X86Memory (lea_reg)

structure WordAccess (a : Authority) (old src dst : Val) : Prop where
  old : ∀ p, DataByte ⟨false,old,8⟩ p → canonical p = true ∧ a.readable p
  new : ∀ p, DataByte ⟨false,src,8⟩ p → canonical p = true ∧ a.readable p
  out : ∀ p, DataByte ⟨true,dst,8⟩ p → canonical p = true ∧ a.writable p

def selectionEvents (pc old src dst : Val) : List Event :=
  [(pc,load .rax .rsi 0 3,[⟨false,old,8⟩]),
   (pc+3#64,load .rdx .rdi 0 3,[⟨false,src,8⟩]),
   (pc+6#64,xorReg .rdx .rax,[]),
   (pc+9#64,andReg .rdx .r13,[]),
   (pc+12#64,xorReg .rax .rdx,[]),
   (pc+15#64,store .r8 .rax 0 3,[⟨true,dst,8⟩]),
   (pc+18#64,advanceReg .rsi,[]),
   (pc+22#64,advanceReg .rdi,[]),
   (pc+26#64,advanceReg .r8,[]),
   (pc+30#64,decrement,[]),
   (pc+32#64,loopBack,[])]

def selectionSchedule (pc old src dst : Val) : Nat → List Event
  | 0 => []
  | n+1 => selectionSchedule pc old src dst n ++
      selectionEvents pc (old+BitVec.ofNat 64 (8*n)) (src+BitVec.ofNat 64 (8*n)) (dst+BitVec.ofNat 64 (8*n))

private theorem read_access (s : Cpu) (dst ptr : GPR) :
    observes s (load dst ptr 0 3) = some [⟨false,s.regs.get ptr,8⟩] := by
  simp [observes,load,setFinite,negateMask,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,source,fromReg,Ea.addr,Ea.offset]

private theorem write_access (s : Cpu) (ptr src : GPR) :
    observes s (store ptr src 0 3) = some [⟨true,s.regs.get ptr,8⟩] := by
  simp [observes,store,setFinite,negateMask,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,source,fromReg,Ea.addr,Ea.offset]

private theorem singleton_grant {a : Authority} {d : DataAccess}
    (granted : ∀ p, DataByte d p → canonical p = true ∧ (if d.write then a.writable p else a.readable p)) :
    ∀ x ∈ [d], ∀ p, DataByte x p → canonical p = true ∧ (if x.write then a.writable p else a.readable p) :=
  fun _ h => (List.mem_singleton.mp h).symm ▸ granted

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem selection_packet_traverse {base : Val} {a : Authority} {s : Cpu} {off : Nat}
    (pc : s.rip = base+BitVec.ofNat 64 off) (entry : CodeAuthority x86ADXInstructions base a)
    (live : s.ms = none) (fits : off+34 ≤ Crypto.Keccak256.byteLength x86ADXInstructions)
    (g : WordAccess a (s.regs.get .rsi) (s.regs.get .rdi) (s.regs.get .r8)) :
    Traverse base a off selection s (selectionEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) (s.regs.get .r8)) (iteration s) := by
  have room {j len : Nat} (within : j+len ≤ 34) :
      off+j+len ≤ Crypto.Keccak256.byteLength x86ADXInstructions := by omega
  have after {t : Cpu} {j : Nat} (rel : t.rip = s.rip+BitVec.ofNat 64 j) :
      t.rip = base+BitVec.ofNat 64 (off+j) := by
    rw [rel,pc,BitVec.ofNat_add,BitVec.add_assoc]
  have left := read_step s .rax .rsi 0 3 live
  let u := step (load .rax .rsi 0 3) s
  have ul : u.ms = none := (congrArg Cpu.ms left).trans live
  have upc : u.rip = s.rip+3#64 := by rw [show u = _ from left]
  have usrc : u.regs.get .rdi = s.regs.get .rdi := by rw [show u = _ from left]; rfl
  have right := read_step u .rdx .rdi 0 3 ul
  let v := step (load .rdx .rdi 0 3) u
  have vl : v.ms = none := (congrArg Cpu.ms right).trans ul
  have vpc : v.rip = s.rip+6#64 := by rw [show v = _ from right]; change u.rip+3#64 = _; rw [upc,BitVec.add_assoc]; rfl
  have fst := xor_effect v .rdx .rax vl
  let w := step (xorReg .rdx .rax) v
  have wl : w.ms = none := (congrArg Cpu.ms fst).trans vl
  have wpc : w.rip = s.rip+9#64 := by rw [show w = _ from fst]; change v.rip+3#64 = _; rw [vpc,BitVec.add_assoc]; rfl
  have snd := and_effect w .rdx .r13 wl
  let x := step (andReg .rdx .r13) w
  have xl : x.ms = none := (congrArg Cpu.ms snd).trans wl
  have xpc : x.rip = s.rip+12#64 := by rw [show x = _ from snd]; change w.rip+3#64 = _; rw [wpc,BitVec.add_assoc]; rfl
  have third := xor_effect x .rax .rdx xl
  let y := step (xorReg .rax .rdx) x
  have yl : y.ms = none := (congrArg Cpu.ms third).trans xl
  have ypc : y.rip = s.rip+15#64 := by rw [show y = _ from third]; change x.rip+3#64 = _; rw [xpc,BitVec.add_assoc]; rfl
  have ydst : y.regs.get .r8 = s.regs.get .r8 := by
    rw [show y = _ from third,show x = _ from snd,show w = _ from fst,show v = _ from right,show u = _ from left]
    rfl
  have save := write_step y .r8 .rax 0 3 yl
  let z := step (store .r8 .rax 0 3) y
  have zl : z.ms = none := (congrArg Cpu.ms save).trans yl
  have zpc : z.rip = s.rip+18#64 := by rw [show z = _ from save]; change y.rip+3#64 = _; rw [ypc,BitVec.add_assoc]; rfl
  have nextSrc := lea_reg z .rsi .rsi 8 4 zl
  let i := step (advanceReg .rsi) z
  have il : i.ms = none := (congrArg Cpu.ms nextSrc).trans zl
  have ipc : i.rip = s.rip+22#64 := by rw [show i = _ from nextSrc]; change z.rip+4#64 = _; rw [zpc,BitVec.add_assoc]; rfl
  have nextOut := lea_reg i .rdi .rdi 8 4 il
  let j := step (advanceReg .rdi) i
  have jl : j.ms = none := (congrArg Cpu.ms nextOut).trans il
  have jpc : j.rip = s.rip+26#64 := by rw [show j = _ from nextOut]; change i.rip+4#64 = _; rw [ipc,BitVec.add_assoc]; rfl
  have nextDst := lea_reg j .r8 .r8 8 4 jl
  let m := step (advanceReg .r8) j
  have ml : m.ms = none := (congrArg Cpu.ms nextDst).trans jl
  have mpc : m.rip = s.rip+30#64 := by rw [show m = _ from nextDst]; change j.rip+4#64 = _; rw [jpc,BitVec.add_assoc]; rfl
  have down := dec_effect m ml
  let k := decreased m
  have kl : k.ms = none := (congrArg Cpu.ms down).trans ml
  have kpc : k.rip = s.rip+32#64 := by rw [show k = _ from down]; change m.rip+2#64 = _; rw [mpc,BitVec.add_assoc]; rfl
  refine ⟨_,_,pc,live,read_access _ _ _,⟨packet_fetched_bytes pc entry (by change off+3 ≤ _; omega),singleton_grant g.old⟩,rfl,?_⟩
  refine ⟨_,_,after upc,ul,(read_access _ _ _).trans (by rw [usrc]),
    ⟨packet_fetched_bytes (after upc) entry (room (by decide : 3+3 ≤ 34)),singleton_grant g.new⟩,
    by rw [upc],?_⟩
  refine ⟨[],_,after vpc,vl,rfl,⟨packet_fetched_bytes (after vpc) entry (room (by decide : 6+3 ≤ 34)),by simp⟩,
    by rw [vpc],?_⟩
  refine ⟨[],_,after wpc,wl,rfl,⟨packet_fetched_bytes (after wpc) entry (room (by decide : 9+3 ≤ 34)),by simp⟩,
    by rw [wpc],?_⟩
  refine ⟨[],_,after xpc,xl,rfl,⟨packet_fetched_bytes (after xpc) entry (room (by decide : 12+3 ≤ 34)),by simp⟩,
    by rw [xpc],?_⟩
  refine ⟨_,_,after ypc,yl,(write_access _ _ _).trans (by rw [ydst]),
    ⟨packet_fetched_bytes (after ypc) entry (room (by decide : 15+3 ≤ 34)),singleton_grant g.out⟩,
    by rw [ypc],?_⟩
  refine ⟨[],_,after zpc,zl,rfl,⟨packet_fetched_bytes (after zpc) entry (room (by decide : 18+4 ≤ 34)),by simp⟩,
    by rw [zpc],?_⟩
  refine ⟨[],_,after ipc,il,rfl,⟨packet_fetched_bytes (after ipc) entry (room (by decide : 22+4 ≤ 34)),by simp⟩,
    by rw [ipc],?_⟩
  refine ⟨[],_,after jpc,jl,rfl,⟨packet_fetched_bytes (after jpc) entry (room (by decide : 26+4 ≤ 34)),by simp⟩,
    by rw [jpc],?_⟩
  refine ⟨[],_,after mpc,ml,rfl,⟨packet_fetched_bytes (after mpc) entry (room (by decide : 30+2 ≤ 34)),by simp⟩,
    by rw [mpc],?_⟩
  refine ⟨[],[],after kpc,kl,rfl,⟨packet_fetched_bytes (after kpc) entry (room (by decide : 32+2 ≤ 34)),by simp⟩,
    by change [(s.rip+32#64,loopBack,[])] = [(k.rip,loopBack,[])]; rw [kpc],rfl,rfl⟩


def selectionSite : Nat := 552

theorem selection_replay {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base+BitVec.ofNat 64 selectionSite)
    (code : loaded x86ADXInstructions base s) (entry : CodeAuthority x86ADXInstructions base a)
    (live : s.ms = none) (rights : WordAccess a (s.regs.get .rsi) (s.regs.get .rdi) (s.regs.get .r8)) :
    LinkedReplay (wrapper base) a s (selectionEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) (s.regs.get .r8))
      (iteration s) :=
  replay_packet selection_image code entry (selection_packet_traverse pc entry live (by decide +kernel) rights)

attribute [local irreducible] selectionMany in
theorem selection_many_replay {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base+BitVec.ofNat 64 selectionSite)
    (code : loaded x86ADXInstructions base s) (entry : CodeAuthority x86ADXInstructions base a)
    (live : s.ms = none) (regions : SelectionRegions s)
    (reads : ∀ i < 36, WordAccess a (s.regs.get .rsi+BitVec.ofNat 64 (8*i))
      (s.regs.get .rdi+BitVec.ofNat 64 (8*i)) (s.regs.get .r8+BitVec.ofNat 64 (8*i)))
    (finite : Bool) (mask : s.regs.get .r13 = finiteMask finite)
    (count : s.regs.get .rcx = 36#64) (n : Nat) (fits : n ≤ 36) :
    LinkedReplay (wrapper base) a s
      (selectionSchedule s.rip (s.regs.get .rsi) (s.regs.get .rdi) (s.regs.get .r8) n) (selectionMany s n) := by
  have valid : canonical s.rip = true := by
    rw [pc]
    exact (entry.code _ (by decide +kernel)).1
  induction n with
  | zero => rw [selectionMany]; exact .nil _
  | succ n ih =>
    let t := selectionMany s n
    have head := ih (by omega)
    have now : Selected s t finite n := many_selected s regions finite mask count live valid n (by omega)
    have placed : t.rip = s.rip := now.pc.trans (if_neg (by omega))
    have grant : WordAccess a (t.regs.get .rsi) (t.regs.get .rdi) (t.regs.get .r8) := by
      rw [now.old,now.dst,now.src]
      exact reads n (by omega)
    have tail := selection_replay (placed.trans pc) (head.keeps_code entry code) entry now.live grant
    rw [placed,now.old,now.dst,now.src] at tail
    rw [selectionMany]
    exact head.append tail

end Crypto.BlsPsi.X86_64.ADX
