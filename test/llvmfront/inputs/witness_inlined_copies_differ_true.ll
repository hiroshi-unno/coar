; ModuleID = 'witness_inlined_copies_differ_true.c'
source_filename = "witness_inlined_copies_differ_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local void @set(i32 noundef %0) #0 !dbg !14 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !18, !DIExpression(), !19)
  %3 = load i32, ptr %2, align 4, !dbg !20
  %4 = mul nsw i32 %3, 2, !dbg !21
  store i32 %4, ptr @x, align 4, !dbg !22
  ret void, !dbg !23
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @t(i32 noundef %0) #0 !dbg !24 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
    #dbg_declare(ptr %3, !29, !DIExpression(), !30)
  store i32 0, ptr %3, align 4, !dbg !31
  %4 = load i32, ptr %3, align 4, !dbg !32
  ret i32 %4, !dbg !33
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !34 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i64, align 8
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !37, !DIExpression(), !38)
    #dbg_declare(ptr %3, !39, !DIExpression(), !42)
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @t, i32 noundef 0) #3, !dbg !43
  %6 = load i64, ptr %3, align 8, !dbg !44
  %7 = call i32 @pthread_join(i64 noundef %6, ptr noundef null), !dbg !45
  call void @set(i32 noundef 1), !dbg !46
    #dbg_declare(ptr %4, !47, !DIExpression(), !48)
  %8 = call i32 @__VERIFIER_nondet_int(), !dbg !49
  store i32 %8, ptr %4, align 4, !dbg !48
  %9 = load i32, ptr %4, align 4, !dbg !50
  call void @set(i32 noundef %9), !dbg !51
  %10 = load i32, ptr @x, align 4, !dbg !52
  %11 = load i32, ptr %4, align 4, !dbg !54
  %12 = mul nsw i32 2, %11, !dbg !55
  %13 = icmp ne i32 %10, %12, !dbg !56
  br i1 %13, label %14, label %15, !dbg !57

14:                                               ; preds = %0
  call void @reach_error(), !dbg !58
  br label %15, !dbg !58

15:                                               ; preds = %14, %0
  store i32 0, ptr %2, align 4, !dbg !59
  %16 = load i32, ptr %2, align 4, !dbg !60
  ret i32 %16, !dbg !61
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, i32 noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

declare i32 @__VERIFIER_nondet_int() #2

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12}
!llvm.ident = !{!13}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 20, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "witness_inlined_copies_differ_true.c", directory: "in", checksumkind: CSK_MD5, checksum: "5e6034c006a50b57578db8fe1c496980")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 7, !"Dwarf Version", i32 5}
!7 = !{i32 2, !"Debug Info Version", i32 3}
!8 = !{i32 1, !"wchar_size", i32 4}
!9 = !{i32 8, !"PIC Level", i32 2}
!10 = !{i32 7, !"PIE Level", i32 2}
!11 = !{i32 7, !"uwtable", i32 2}
!12 = !{i32 7, !"frame-pointer", i32 2}
!13 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!14 = distinct !DISubprogram(name: "set", scope: !3, file: !3, line: 21, type: !15, scopeLine: 22, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!15 = !DISubroutineType(types: !16)
!16 = !{null, !5}
!17 = !{}
!18 = !DILocalVariable(name: "n", arg: 1, scope: !14, file: !3, line: 21, type: !5)
!19 = !DILocation(line: 21, column: 14, scope: !14)
!20 = !DILocation(line: 23, column: 7, scope: !14)
!21 = !DILocation(line: 23, column: 9, scope: !14)
!22 = !DILocation(line: 23, column: 5, scope: !14)
!23 = !DILocation(line: 24, column: 3, scope: !14)
!24 = distinct !DISubprogram(name: "t", scope: !3, file: !3, line: 27, type: !25, scopeLine: 28, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!25 = !DISubroutineType(types: !26)
!26 = !{!5, !5}
!27 = !DILocalVariable(name: "a", arg: 1, scope: !24, file: !3, line: 27, type: !5)
!28 = !DILocation(line: 27, column: 11, scope: !24)
!29 = !DILocalVariable(name: "__retres", scope: !24, file: !3, line: 29, type: !5)
!30 = !DILocation(line: 29, column: 7, scope: !24)
!31 = !DILocation(line: 30, column: 12, scope: !24)
!32 = !DILocation(line: 31, column: 10, scope: !24)
!33 = !DILocation(line: 31, column: 3, scope: !24)
!34 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 34, type: !35, scopeLine: 35, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!35 = !DISubroutineType(types: !36)
!36 = !{!5}
!37 = !DILocalVariable(name: "__retres", scope: !34, file: !3, line: 36, type: !5)
!38 = !DILocation(line: 36, column: 7, scope: !34)
!39 = !DILocalVariable(name: "th", scope: !34, file: !3, line: 37, type: !40)
!40 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !3, line: 2, baseType: !41)
!41 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!42 = !DILocation(line: 37, column: 13, scope: !34)
!43 = !DILocation(line: 38, column: 3, scope: !34)
!44 = !DILocation(line: 39, column: 16, scope: !34)
!45 = !DILocation(line: 39, column: 3, scope: !34)
!46 = !DILocation(line: 40, column: 3, scope: !34)
!47 = !DILocalVariable(name: "k", scope: !34, file: !3, line: 41, type: !5)
!48 = !DILocation(line: 41, column: 7, scope: !34)
!49 = !DILocation(line: 41, column: 11, scope: !34)
!50 = !DILocation(line: 42, column: 7, scope: !34)
!51 = !DILocation(line: 42, column: 3, scope: !34)
!52 = !DILocation(line: 43, column: 7, scope: !53)
!53 = distinct !DILexicalBlock(scope: !34, file: !3, line: 43, column: 7)
!54 = !DILocation(line: 43, column: 16, scope: !53)
!55 = !DILocation(line: 43, column: 14, scope: !53)
!56 = !DILocation(line: 43, column: 9, scope: !53)
!57 = !DILocation(line: 43, column: 7, scope: !34)
!58 = !DILocation(line: 43, column: 19, scope: !53)
!59 = !DILocation(line: 44, column: 12, scope: !34)
!60 = !DILocation(line: 45, column: 10, scope: !34)
!61 = !DILocation(line: 45, column: 3, scope: !34)
