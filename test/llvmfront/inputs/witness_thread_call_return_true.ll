; ModuleID = 'witness_thread_call_return_true.c'
source_filename = "witness_thread_call_return_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0
@y = dso_local global i32 0, align 4, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @f() #0 !dbg !16 {
  store i32 1, ptr @x, align 4, !dbg !19
  %1 = load i32, ptr @x, align 4, !dbg !20
  ret i32 %1, !dbg !21
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @t(i32 noundef %0) #0 !dbg !22 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !26, !DIExpression(), !27)
    #dbg_declare(ptr %3, !28, !DIExpression(), !29)
  store i32 0, ptr %3, align 4, !dbg !30
  %4 = load i32, ptr %3, align 4, !dbg !31
  ret i32 %4, !dbg !32
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !33 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i64, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !34, !DIExpression(), !35)
    #dbg_declare(ptr %3, !36, !DIExpression(), !39)
  %4 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @t, i32 noundef 0) #3, !dbg !40
  %5 = load i64, ptr %3, align 8, !dbg !41
  %6 = call i32 @pthread_join(i64 noundef %5, ptr noundef null), !dbg !42
  %7 = call i32 @f(), !dbg !43
  store i32 %7, ptr @y, align 4, !dbg !44
  %8 = load i32, ptr @y, align 4, !dbg !45
  %9 = icmp ne i32 %8, 1, !dbg !47
  br i1 %9, label %10, label %11, !dbg !48

10:                                               ; preds = %0
  call void @reach_error(), !dbg !49
  br label %11, !dbg !49

11:                                               ; preds = %10, %0
  store i32 0, ptr %2, align 4, !dbg !50
  %12 = load i32, ptr %2, align 4, !dbg !51
  ret i32 %12, !dbg !52
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, i32 noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!8, !9, !10, !11, !12, !13, !14}
!llvm.ident = !{!15}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 18, type: !7, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "witness_thread_call_return_true.c", directory: "in", checksumkind: CSK_MD5, checksum: "dd857ecf59a6fe4194310d6bbdf5a130")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "y", scope: !2, file: !3, line: 19, type: !7, isLocal: false, isDefinition: true)
!7 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!8 = !{i32 7, !"Dwarf Version", i32 5}
!9 = !{i32 2, !"Debug Info Version", i32 3}
!10 = !{i32 1, !"wchar_size", i32 4}
!11 = !{i32 8, !"PIC Level", i32 2}
!12 = !{i32 7, !"PIE Level", i32 2}
!13 = !{i32 7, !"uwtable", i32 2}
!14 = !{i32 7, !"frame-pointer", i32 2}
!15 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!16 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 20, type: !17, scopeLine: 21, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!17 = !DISubroutineType(types: !18)
!18 = !{!7}
!19 = !DILocation(line: 22, column: 5, scope: !16)
!20 = !DILocation(line: 23, column: 10, scope: !16)
!21 = !DILocation(line: 23, column: 3, scope: !16)
!22 = distinct !DISubprogram(name: "t", scope: !3, file: !3, line: 26, type: !23, scopeLine: 27, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !25)
!23 = !DISubroutineType(types: !24)
!24 = !{!7, !7}
!25 = !{}
!26 = !DILocalVariable(name: "a", arg: 1, scope: !22, file: !3, line: 26, type: !7)
!27 = !DILocation(line: 26, column: 11, scope: !22)
!28 = !DILocalVariable(name: "__retres", scope: !22, file: !3, line: 28, type: !7)
!29 = !DILocation(line: 28, column: 7, scope: !22)
!30 = !DILocation(line: 29, column: 12, scope: !22)
!31 = !DILocation(line: 30, column: 10, scope: !22)
!32 = !DILocation(line: 30, column: 3, scope: !22)
!33 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 33, type: !17, scopeLine: 34, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !25)
!34 = !DILocalVariable(name: "__retres", scope: !33, file: !3, line: 35, type: !7)
!35 = !DILocation(line: 35, column: 7, scope: !33)
!36 = !DILocalVariable(name: "th", scope: !33, file: !3, line: 36, type: !37)
!37 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !3, line: 2, baseType: !38)
!38 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!39 = !DILocation(line: 36, column: 13, scope: !33)
!40 = !DILocation(line: 37, column: 3, scope: !33)
!41 = !DILocation(line: 38, column: 16, scope: !33)
!42 = !DILocation(line: 38, column: 3, scope: !33)
!43 = !DILocation(line: 39, column: 7, scope: !33)
!44 = !DILocation(line: 39, column: 5, scope: !33)
!45 = !DILocation(line: 40, column: 7, scope: !46)
!46 = distinct !DILexicalBlock(scope: !33, file: !3, line: 40, column: 7)
!47 = !DILocation(line: 40, column: 9, scope: !46)
!48 = !DILocation(line: 40, column: 7, scope: !33)
!49 = !DILocation(line: 40, column: 15, scope: !46)
!50 = !DILocation(line: 41, column: 12, scope: !33)
!51 = !DILocation(line: 42, column: 10, scope: !33)
!52 = !DILocation(line: 42, column: 3, scope: !33)
