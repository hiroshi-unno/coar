; ModuleID = 'adv/r6b_false.c'
source_filename = "adv/r6b_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !17
  store i32 %6, ptr %2, align 4, !dbg !16
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  %7 = call i32 @__VERIFIER_nondet_int(), !dbg !20
  store i32 %7, ptr %3, align 4, !dbg !19
    #dbg_declare(ptr %4, !21, !DIExpression(), !22)
  store i32 0, ptr %4, align 4, !dbg !22
    #dbg_declare(ptr %5, !23, !DIExpression(), !25)
  store i32 0, ptr %5, align 4, !dbg !25
  br label %8, !dbg !26

8:                                                ; preds = %19, %0
  %9 = load i32, ptr %5, align 4, !dbg !27
  %10 = load i32, ptr %3, align 4, !dbg !29
  %11 = icmp slt i32 %9, %10, !dbg !30
  br i1 %11, label %12, label %22, !dbg !31

12:                                               ; preds = %8
  %13 = load i32, ptr %5, align 4, !dbg !32
  %14 = icmp eq i32 %13, 5, !dbg !35
  br i1 %14, label %15, label %18, !dbg !36

15:                                               ; preds = %12
  %16 = load i32, ptr %2, align 4, !dbg !37
  %17 = sdiv i32 100, %16, !dbg !38
  store i32 %17, ptr %4, align 4, !dbg !39
  br label %18, !dbg !40

18:                                               ; preds = %15, %12
  br label %19, !dbg !41

19:                                               ; preds = %18
  %20 = load i32, ptr %5, align 4, !dbg !42
  %21 = add nsw i32 %20, 1, !dbg !42
  store i32 %21, ptr %5, align 4, !dbg !42
  br label %8, !dbg !43, !llvm.loop !44

22:                                               ; preds = %8
  %23 = load i32, ptr %2, align 4, !dbg !46
  %24 = icmp eq i32 %23, 0, !dbg !48
  br i1 %24, label %25, label %29, !dbg !49

25:                                               ; preds = %22
  %26 = load i32, ptr %3, align 4, !dbg !50
  %27 = icmp eq i32 %26, 5, !dbg !51
  br i1 %27, label %28, label %29, !dbg !52

28:                                               ; preds = %25
  call void @reach_error(), !dbg !53
  br label %29, !dbg !53

29:                                               ; preds = %28, %25, %22
  %30 = load i32, ptr %4, align 4, !dbg !54
  ret i32 %30, !dbg !55
}

declare i32 @__VERIFIER_nondet_int() #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "adv/r6b_false.c", directory: "/s", checksumkind: CSK_MD5, checksum: "e7d27f7ae99209f4790287d0183b9f59")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 3, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "d", scope: !10, file: !1, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 22, scope: !10)
!17 = !DILocation(line: 3, column: 26, scope: !10)
!18 = !DILocalVariable(name: "n", scope: !10, file: !1, line: 3, type: !13)
!19 = !DILocation(line: 3, column: 51, scope: !10)
!20 = !DILocation(line: 3, column: 55, scope: !10)
!21 = !DILocalVariable(name: "t", scope: !10, file: !1, line: 3, type: !13)
!22 = !DILocation(line: 3, column: 80, scope: !10)
!23 = !DILocalVariable(name: "i", scope: !24, file: !1, line: 3, type: !13)
!24 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 87)
!25 = !DILocation(line: 3, column: 96, scope: !24)
!26 = !DILocation(line: 3, column: 92, scope: !24)
!27 = !DILocation(line: 3, column: 103, scope: !28)
!28 = distinct !DILexicalBlock(scope: !24, file: !1, line: 3, column: 87)
!29 = !DILocation(line: 3, column: 107, scope: !28)
!30 = !DILocation(line: 3, column: 105, scope: !28)
!31 = !DILocation(line: 3, column: 87, scope: !24)
!32 = !DILocation(line: 3, column: 121, scope: !33)
!33 = distinct !DILexicalBlock(scope: !34, file: !1, line: 3, column: 121)
!34 = distinct !DILexicalBlock(scope: !28, file: !1, line: 3, column: 115)
!35 = !DILocation(line: 3, column: 123, scope: !33)
!36 = !DILocation(line: 3, column: 121, scope: !34)
!37 = !DILocation(line: 3, column: 139, scope: !33)
!38 = !DILocation(line: 3, column: 137, scope: !33)
!39 = !DILocation(line: 3, column: 131, scope: !33)
!40 = !DILocation(line: 3, column: 129, scope: !33)
!41 = !DILocation(line: 3, column: 142, scope: !34)
!42 = !DILocation(line: 3, column: 111, scope: !28)
!43 = !DILocation(line: 3, column: 87, scope: !28)
!44 = distinct !{!44, !31, !45}
!45 = !DILocation(line: 3, column: 142, scope: !24)
!46 = !DILocation(line: 3, column: 148, scope: !47)
!47 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 148)
!48 = !DILocation(line: 3, column: 150, scope: !47)
!49 = !DILocation(line: 3, column: 155, scope: !47)
!50 = !DILocation(line: 3, column: 158, scope: !47)
!51 = !DILocation(line: 3, column: 160, scope: !47)
!52 = !DILocation(line: 3, column: 148, scope: !10)
!53 = !DILocation(line: 3, column: 166, scope: !47)
!54 = !DILocation(line: 3, column: 188, scope: !10)
!55 = !DILocation(line: 3, column: 181, scope: !10)
